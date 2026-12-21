#include "common/factor_common.hpp"
#include "common/mont128.hpp"
#include "common/qform.hpp"
#include "common/subexp_stores.hpp"
#include "common/u256_mont.hpp"

#include <gmp.h>

#include <sys/resource.h>

#include <algorithm>
#include <atomic>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <iostream>
#include <queue>
#include <set>
#include <string>
#include <thread>
#include <tuple>
#include <utility>
#include <vector>

using namespace open3;

namespace {

// =============================================================================
// GMP <-> u128 / i128 Helpers
// =============================================================================

inline double peak_rss_mb() {
    struct rusage ru{};
    getrusage(RUSAGE_SELF, &ru);
#ifdef __APPLE__
    return (double)ru.ru_maxrss / (1024.0 * 1024.0);
#else
    return (double)ru.ru_maxrss / 1024.0;
#endif
}

inline double mpz_log_d(const mpz_t x) {
    long exp2 = 0;
    double mant = mpz_get_d_2exp(&exp2, x);
    if (mant <= 0.0) return 0.0;
    return std::log(mant) + (double)exp2 * std::log(2.0);
}

inline void mpz_set_u128(mpz_t dst, u128 val) {
    mpz_set_ui(dst, (u64)(val >> 64));
    mpz_mul_2exp(dst, dst, 64);
    mpz_add_ui(dst, dst, (u64)val);
}

inline void mpz_set_i128(mpz_t dst, i128 val) {
    if (val >= 0) mpz_set_u128(dst, (u128)val);
    else { mpz_set_u128(dst, (u128)(-val)); mpz_neg(dst, dst); }
}

inline u128 mpz_get_u128(const mpz_t src) {
    u64 lo = mpz_size(src) >= 1 ? (u64)mpz_getlimbn(src, 0) : 0;
    u64 hi = mpz_size(src) >= 2 ? (u64)mpz_getlimbn(src, 1) : 0;
    return ((u128)hi << 64) | lo;
}

inline i128 mpz_get_i128(const mpz_t src) {
    int sgn = mpz_sgn(src);
    if (sgn == 0) return 0;
    u128 mag = mpz_get_u128(src);
    return (sgn < 0) ? -(i128)mag : (i128)mag;
}

// =============================================================================
// 1. Multi-Precision Knuth-Schroeppel & Imaginary Multiplier Selectors
// =============================================================================

std::pair<u64, std::string> choose_ks_mpz(const mpz_t N, bool require_1mod8 = false, u32 max_k = 97, u32 score_bound = 100) {
    auto small_p = primes_up_to(score_bound);
    u64 best_k = 1;
    double best_score = -1e18;
    u32 N_mod8 = (u32)(mpz_get_ui(N) & 7ULL);

    for (u32 k = 1; k <= max_k; ++k) {
        if (!is_squarefree_u32(k)) continue;
        u64 g = gcd_u64(mpz_fdiv_ui(N, k), k);
        if (g > 1 && mpz_cmp_ui(N, g) > 0) return {k, std::to_string(g)};
        u32 mod8 = (k * N_mod8) & 7U;
        if (require_1mod8 && mod8 != 1) continue;

        double score = -0.5 * std::log((double)k);
        if (mod8 == 1) score += 2.0 * std::log(2.0);
        else if (mod8 == 5) score += 1.0 * std::log(2.0);
        else score += 0.5 * std::log(2.0);

        for (u32 p : small_p) {
            if (p == 2) continue;
            u64 kN_mod_p = (mpz_fdiv_ui(N, p) * (k % p)) % p;
            if (kN_mod_p == 0) score += std::log((double)p) / (double)p;
            else if (legendre_u64(kN_mod_p, p) == 1) score += (2.0 * std::log((double)p)) / (double)p;
        }
        if (score > best_score) {
            best_score = score;
            best_k = k;
        }
    }
    return {best_k, ""};
}

// Imaginary multiplier selector for Delta = -k*N === 1 (mod 8)
std::pair<u64, std::string> choose_imag_mult_mpz(const mpz_t N, bool require_1mod8 = true, u32 max_k = 120, u32 score_bound = 100) {
    auto small_p = primes_up_to(score_bound);
    u64 best_k = 1;
    double best_score = -1e18;
    u32 N_mod8 = (u32)(mpz_get_ui(N) & 7ULL);

    for (u32 k = 1; k <= max_k; ++k) {
        if (!is_squarefree_u32(k)) continue;
        u64 g = gcd_u64(mpz_fdiv_ui(N, k), k);
        if (g > 1 && mpz_cmp_ui(N, g) > 0) return {k, std::to_string(g)};
        // (-k*N) mod 8 == (8 - (k*N mod 8)) & 7
        u32 mod8 = (8U - ((k * N_mod8) & 7U)) & 7U;
        if (require_1mod8 && mod8 != 1) continue;
        if ((mod8 & 3U) != 1U) continue;

        double score = -0.5 * std::log((double)k);
        if (mod8 == 1) score += 2.0 * std::log(2.0);
        for (u32 p : small_p) {
            if (p == 2) continue;
            u64 kn_mod = (mpz_fdiv_ui(N, p) * (k % p)) % p;
            if (kn_mod == 0) {
                score -= 0.1 * std::log((double)p) / (double)p;
            } else {
                u64 neg_kn = p - kn_mod;
                if (legendre_u64(neg_kn, p) == 1) score += (2.0 * std::log((double)p)) / (double)p;
            }
        }
        if (score > best_score) {
            best_score = score;
            best_k = k;
        }
    }
    return {best_k, ""};
}

struct FactorBaseMP {
    u64 k = 1;
    u32 B = 0;
    std::vector<u32> odd_primes;
    std::vector<u32> roots; // QS: sqrt(kN) mod p (0 if p|k); CG: odd b_p in [1,p-1] with b_p^2 == -kN (mod 4p)
    u32 direct_factor = 0;
};

FactorBaseMP build_fb_qs_mpz(const mpz_t N, u64 k, u32 B) {
    FactorBaseMP fb;
    fb.k = k;
    fb.B = B;
    auto all_p = primes_up_to(B);
    fb.odd_primes.reserve(all_p.size() / 2 + 16);
    fb.roots.reserve(all_p.size() / 2 + 16);
    for (u32 p : all_p) {
        if (p == 2) continue;
        u64 n_mod = mpz_fdiv_ui(N, p);
        if (n_mod == 0 && mpz_cmp_ui(N, p) > 0) { fb.direct_factor = p; return fb; }
        u64 kn_mod = (n_mod * (k % p)) % p;
        if (kn_mod == 0) {
            fb.odd_primes.push_back(p);
            fb.roots.push_back(0);
            continue;
        }
        i64 r = tonelli_shanks_u64(kn_mod, p);
        if (r >= 0) {
            fb.odd_primes.push_back(p);
            fb.roots.push_back((u32)r);
        }
    }
    return fb;
}

FactorBaseMP build_fb_cg_mpz(const mpz_t N, u64 k, u32 B) {
    FactorBaseMP fb;
    fb.k = k;
    fb.B = B;
    auto all_p = primes_up_to(B);
    fb.odd_primes.reserve(all_p.size() / 2 + 16);
    fb.roots.reserve(all_p.size() / 2 + 16);
    for (u32 p : all_p) {
        if (p == 2) continue;
        u64 n_mod = mpz_fdiv_ui(N, p);
        if (n_mod == 0 && mpz_cmp_ui(N, p) > 0) { fb.direct_factor = p; return fb; }
        u64 kn_mod = (n_mod * (k % p)) % p;
        if (kn_mod == 0) continue; // skip ramified primes dividing k
        u64 delta_mod = p - kn_mod; // (-k*N) mod p
        i64 r = tonelli_shanks_u64(delta_mod, p);
        if (r <= 0) continue;
        u32 b_p = ((u32)r & 1U) ? (u32)r : (p - (u32)r); // odd root in [1, p-1]
        fb.odd_primes.push_back(p);
        fb.roots.push_back(b_p);
    }
    return fb;
}

// =============================================================================
// 2. Native GMP Bernstein Batch-Smoothness Product/Remainder Tree
// =============================================================================

struct BernsteinBatchSmoothGMP {
    mpz_t P;
    size_t P_bits = 0;
    double setup_s = 0.0;
    double total_tree_s = 0.0;
    size_t total_candidates = 0;
    size_t total_chunks = 0;

    explicit BernsteinBatchSmoothGMP(const std::vector<u32>& odd_primes) {
        double t0 = now_sec();
        mpz_init_set_ui(P, 1);
        if (!odd_primes.empty()) build_prime_prod_range(P, odd_primes, 0, odd_primes.size());
        P_bits = mpz_sizeinbase(P, 2);
        setup_s = now_sec() - t0;
    }

    ~BernsteinBatchSmoothGMP() { mpz_clear(P); }
    BernsteinBatchSmoothGMP(const BernsteinBatchSmoothGMP&) = delete;
    BernsteinBatchSmoothGMP& operator=(const BernsteinBatchSmoothGMP&) = delete;

    static void build_prime_prod_range(mpz_t out, const std::vector<u32>& ps, size_t l, size_t r) {
        if (r - l <= 8) {
            u128 acc = 1;
            mpz_set_ui(out, 1);
            for (size_t i = l; i < r; ++i) {
                u32 p = ps[i];
                if (acc > (~(u128)0) / p) {
                    mpz_t tmp; mpz_init(tmp); mpz_set_u128(tmp, acc);
                    mpz_mul(out, out, tmp); mpz_clear(tmp); acc = p;
                } else acc *= p;
            }
            if (acc > 1) {
                mpz_t tmp; mpz_init(tmp); mpz_set_u128(tmp, acc);
                mpz_mul(out, out, tmp); mpz_clear(tmp);
            }
            return;
        }
        size_t mid = l + ((r - l) >> 1);
        mpz_t L, R; mpz_init(L); mpz_init(R);
        build_prime_prod_range(L, ps, l, mid);
        build_prime_prod_range(R, ps, mid, r);
        mpz_mul(out, L, R);
        mpz_clear(L); mpz_clear(R);
    }

    void extract_smooth_parts(const std::vector<u128>& zs, std::vector<std::pair<u128, u128>>& out) {
        double t0 = now_sec();
        const size_t n = zs.size();
        total_candidates += n;
        out.assign(n, {1, 1});

        std::vector<size_t> odd_idxs;
        std::vector<u128> odd_vals, twos;
        odd_idxs.reserve(n); odd_vals.reserve(n); twos.reserve(n);

        for (size_t i = 0; i < n; ++i) {
            u128 z = zs[i];
            if (z == 0) { out[i] = {0, 0}; continue; }
            int tz = ctz_u128(z);
            u128 z_odd = z >> tz;
            if (z_odd == 1) out[i] = {z, 1};
            else {
                odd_idxs.push_back(i);
                odd_vals.push_back(z_odd);
                twos.push_back((u128)1 << tz);
            }
        }

        const size_t target_bits = std::max<size_t>(P_bits, 8192);
        const size_t m = odd_vals.size();
        size_t pos = 0;

        struct MpzBox {
            mpz_t z;
            MpzBox() { mpz_init(z); }
            ~MpzBox() { mpz_clear(z); }
            MpzBox(const MpzBox&) = delete;
            MpzBox& operator=(const MpzBox&) = delete;
            MpzBox(MpzBox&& o) noexcept { mpz_init(z); mpz_swap(z, o.z); }
        };
        struct MpzVec {
            std::vector<MpzBox> v;
            explicit MpzVec(size_t sz) : v(sz) {}
            MpzVec(MpzVec&& o) noexcept : v(std::move(o.v)) {}
            MpzVec(const MpzVec&) = delete;
        };

        while (pos < m) {
            size_t chunk_start = pos, acc_bits = 0;
            int max_z_bits = 0;
            while (pos < m && (acc_bits < target_bits || pos == chunk_start)) {
                int bl = bit_length_u128(odd_vals[pos]);
                acc_bits += (size_t)bl;
                if (bl > max_z_bits) max_z_bits = bl;
                ++pos;
            }
            const size_t csz = pos - chunk_start;
            ++total_chunks;

            std::vector<MpzVec> ptree;
            ptree.emplace_back(csz);
            for (size_t i = 0; i < csz; ++i) {
                u128 val = odd_vals[chunk_start + i];
                if (val <= UINT64_MAX) mpz_set_ui(ptree[0].v[i].z, (u64)val);
                else mpz_set_u128(ptree[0].v[i].z, val);
            }
            while (ptree.back().v.size() > 1) {
                const auto& prev = ptree.back().v;
                size_t psz = prev.size(), nsz = (psz + 1) >> 1;
                MpzVec nxt(nsz);
                for (size_t i = 0; i + 1 < psz; i += 2) mpz_mul(nxt.v[i >> 1].z, prev[i].z, prev[i + 1].z);
                if (psz & 1) mpz_set(nxt.v[nsz - 1].z, prev[psz - 1].z);
                ptree.push_back(std::move(nxt));
            }

            MpzVec rems(1);
            mpz_tdiv_r(rems.v[0].z, P, ptree.back().v[0].z);
            for (size_t lvl = ptree.size() - 1; lvl-- > 0;) {
                const auto& nodes = ptree[lvl].v;
                size_t ln = nodes.size();
                MpzVec nxt_rems(ln);
                for (size_t i = 0; i < ln; ++i) {
                    const mpz_t& pr = rems.v[i >> 1].z;
                    if (mpz_sgn(pr) == 0) mpz_set_ui(nxt_rems.v[i].z, 0);
                    else mpz_tdiv_r(nxt_rems.v[i].z, pr, nodes[i].z);
                }
                rems.v.swap(nxt_rems.v);
            }

            int max_exp = (int)(0.631 * max_z_bits) + 2;
            int e_sq = 0;
            while ((1 << e_sq) < max_exp) ++e_sq;

            for (size_t li = 0; li < csz; ++li) {
                size_t g_idx = chunk_start + li;
                u128 z_odd = odd_vals[g_idx];
                u128 u;
                if (mpz_sgn(rems.v[li].z) == 0) {
                    u = z_odd;
                } else if (z_odd <= UINT64_MAX) {
                    u64 z64 = (u64)z_odd;
                    u64 y = (u64)mpz_get_ui(rems.v[li].z);
                    for (int s = 0; s < e_sq; ++s) y = mulmod_u64(y, y, z64);
                    u = gcd_u64(y, z64);
                } else {
                    u128 r128 = mpz_get_u128(rems.v[li].z);
                    Mont128 mz(z_odd);
                    u128 ym = mz.to_mont(r128);
                    for (int s = 0; s < e_sq; ++s) ym = mz.sqr(ym);
                    u = gcd_u128(mz.from_mont(ym), z_odd);
                }
                out[odd_idxs[g_idx]] = {u * twos[g_idx], z_odd / u};
            }
        }
        total_tree_s += now_sec() - t0;
    }
};

// =============================================================================
// 3. Result Struct & Parameter Schedule (40b -> 224+ bits)
// =============================================================================

struct SubexpResult {
    std::string method;
    bool found = false;
    std::string p_str;
    std::string q_str;
    u32 B = 0;
    size_t K = 0;
    u64 k = 0;
    size_t polys = 0;
    size_t cands = 0;
    size_t survivors = 0;
    size_t fulls = 0;
    size_t direct_fulls = 0;
    size_t lp1_partials = 0;
    size_t lp2_partials = 0;
    size_t lp_combined = 0;
    double avg_cand_bits = 0.0;
    double t_main = 0.0;
    double t_cof = 0.0;
    double t_la = 0.0;
    double t_total = 0.0;
    int mitm_s = 0;
    int threads = 1;
    bool used_2lp = false;
    bool used_bl = false;
    size_t sge_rows = 0;
    size_t sge_cols = 0;
    size_t bl_iters = 0;
};

struct ParamChoice {
    u32 B;
    u32 lp_mult;
    bool use_2lp;
    u32 sieve_M;
};

ParamChoice choose_params(int bits, const std::string& style, int lp2_override) {
    double lnN = (double)bits * std::log(2.0);
    double L_half = std::exp(std::sqrt(lnN * std::log(lnN)));
    ParamChoice pc{};

    if (style == "cl_mitm" || style == "mitm") {
        pc.B = (u32)std::max(140.0, std::round(0.32 * std::pow(L_half, 0.51)));
        pc.lp_mult = (bits >= 96) ? 45 : 35;
        pc.use_2lp = (bits >= 92);
        pc.sieve_M = 0;
    } else if (style == "mpqs") {
        pc.B = (u32)std::max(180.0, std::round(0.42 * std::pow(L_half, 0.54)));
        pc.lp_mult = (bits >= 144) ? 55 : ((bits >= 104) ? 45 : 35);
        pc.use_2lp = (bits >= 160);
        if (bits <= 72) pc.sieve_M = 8192;
        else if (bits <= 88) pc.sieve_M = 16384;
        else if (bits <= 104) pc.sieve_M = 32768;
        else if (bits <= 128) pc.sieve_M = 65536;
        else if (bits <= 160) pc.sieve_M = 98304;
        else pc.sieve_M = 131072;
    } else { // siqs
        pc.use_2lp = (bits >= 176);
        if (lp2_override < 0) pc.use_2lp = false;
        else if (lp2_override > 0) pc.use_2lp = true;

        // Block-Lanczos-tuned FB schedule: larger optimal B cuts sieved candidates sharply while BL stays <10% of wall-clock!
        if (pc.use_2lp && bits >= 208) {
            pc.B = (u32)std::max(180.0, std::round(0.24 * std::pow(L_half, 0.525)));
        } else {
            double scale = pc.use_2lp ? 0.34 : 0.38;
            double expo = pc.use_2lp ? ((bits >= 184) ? 0.514 : 0.520) : ((bits >= 184) ? 0.524 : 0.528);
            pc.B = (u32)std::max(180.0, std::round(scale * std::pow(L_half, expo)));
        }
        pc.lp_mult = (bits >= 240) ? 75 : ((bits >= 176) ? 65 : ((bits >= 144) ? 50 : ((bits >= 104) ? 40 : 35)));

        if (bits <= 72) pc.sieve_M = 8192;
        else if (bits <= 88) pc.sieve_M = 16384;
        else if (bits <= 104) pc.sieve_M = 32768;
        else if (bits <= 128) pc.sieve_M = 65536;
        else if (bits <= 160) pc.sieve_M = 98304;
        else if (bits <= 184) pc.sieve_M = 131072;
        else if (bits <= 208) pc.sieve_M = 196608;
        else if (bits <= 264) pc.sieve_M = 262144;
        else if (bits <= 288) pc.sieve_M = 393216;
        else pc.sieve_M = 524288;
    }

    if (lp2_override < 0) pc.use_2lp = false;
    else if (lp2_override > 0) pc.use_2lp = true;
    return pc;
}

// =============================================================================
// 4. Engine 2A (NEW — Deliverable 1): Native Cl(-kN)-MITM + Bernstein
//    (Zero-division 2-adic c = (b^2+kN)/(4a), 1LP+2LP signed cycles, Seysen GF(2)!)
// =============================================================================

// Exact U-bowl minimizer for Cl(-kN)-MITM with half-modulus mod_M = 2 * a_odd!
//   Because b odd automatically satisfies b^2 + kN === 0 (mod 8) when -kN === 1 (mod 8),
//   fixing basis[s-1] to + eliminates +-b duplicates while halving the CRT modulus to 2*a_odd!
//   With sL = min(8, (s+1)/2), gap in L_vec is (2*a_odd) / 2^sL, so:
//   E[c(a_odd)] = (mu2 * 4 / (4 * 2^delta * 2^{2*sL})) * a_odd + D / (4 * 2^delta * a_odd)
//               = (mu2 / (2^delta * 2^{2*sL})) * a_odd + D / (4 * 2^delta * a_odd),
//   where delta = use_p2 ? 1 : 0 and mu2 = k_nearest^2 / 12.
//   Optimal a_odd* = 2^{sL - 1} * sqrt(D / mu2)!
std::pair<int, double> choose_cg_mitm_s_and_opt(
    int D_bits,
    const std::vector<u32>& odd_primes,
    bool use_p2,
    int k_nearest
) {
    const double delta_f = use_p2 ? 2.0 : 1.0;
    const double mu2 = std::max(0.25, (double)(k_nearest * k_nearest) / 12.0);
    const double log2_sqrtD = 0.5 * (double)D_bits;
    const double log2_c_b_base = std::log2(mu2 / delta_f);
    const double log2_c_d_base = (double)D_bits - std::log2(4.0 * delta_f);

    int best_s = 4;
    double best_score = 1e18;
    double best_log2_aopt = log2_sqrtD;

    double log2_min_a = 0.0;
    const int max_s = std::min<int>((int)odd_primes.size() - 2, 16);
    for (int s = 1; s <= max_s; ++s) {
        log2_min_a += std::log2((double)odd_primes[s - 1]);
        int sL = std::min(8, (s + 1) >> 1);
        if (s < 4 || s - 1 - sL < 1) continue; // need >= 1 free element in R_vec

        double log2_aopt = (double)(sL - 1) + log2_sqrtD - 0.5 * std::log2(mu2);
        if (log2_aopt > 118.0 || log2_min_a > 118.0) break;

        double log2_a_eff = std::max(log2_aopt, log2_min_a + 0.6);
        double log2_t1 = log2_c_b_base - 2.0 * (double)sL + log2_a_eff;
        double log2_t2 = log2_c_d_base - log2_a_eff;
        double mx = std::max(log2_t1, log2_t2);
        double mn = std::min(log2_t1, log2_t2);
        double log2_c = mx + std::log2(1.0 + std::pow(2.0, mn - mx));

        // Mild tie-breaker: prefer larger R_vec (amortizes CRT basis setup across more candidates!)
        int sR = s - 1 - sL;
        double setup_pen = (sR < 4) ? 0.35 : ((sR < 5) ? 0.12 : 0.0);
        if (log2_c + setup_pen < best_score) {
            best_score = log2_c + setup_pen;
            best_s = s;
            best_log2_aopt = log2_a_eff;
        }
    }
    return {best_s, best_log2_aopt};
}

SubexpResult factor_cl_mitm_bernstein(
    const mpz_t mpN,
    u32 B_override = 0,
    int k_nearest = 4,
    size_t max_cands = 8000000,
    int lp2_override = 0,
    u64 k_override = 0
) {
    double t0 = now_sec();
    SubexpResult res;
    res.method = "Cl(-kN)-MITM+Bernstein";

    int bits = (int)mpz_sizeinbase(mpN, 2);
    u64 k = k_override;
    if (k == 0) {
        auto [k_best, dir] = choose_imag_mult_mpz(mpN, true);
        if (!dir.empty()) {
            mpz_t mf, mq; mpz_init_set_str(mf, dir.c_str(), 10); mpz_init(mq);
            mpz_divexact(mq, mpN, mf);
            if (mpz_cmp(mf, mq) > 0) mpz_swap(mf, mq);
            res.found = true; res.p_str = mpz_to_str(mf); res.q_str = mpz_to_str(mq);
            mpz_clear(mf); mpz_clear(mq); res.t_total = now_sec() - t0; return res;
        }
        k = k_best;
    }

    auto pc = choose_params(bits, "cl_mitm", lp2_override);
    res.used_2lp = pc.use_2lp;
    u32 B = B_override ? B_override : pc.B;
    auto fb = build_fb_cg_mpz(mpN, k, B);
    if (fb.direct_factor > 1) {
        mpz_t mf, mq; mpz_init_set_ui(mf, fb.direct_factor); mpz_init(mq);
        mpz_divexact(mq, mpN, mf);
        if (mpz_cmp(mf, mq) > 0) mpz_swap(mf, mq);
        res.found = true; res.p_str = mpz_to_str(mf); res.q_str = mpz_to_str(mq);
        mpz_clear(mf); mpz_clear(mq); res.t_total = now_sec() - t0; return res;
    }

    mpz_t mp_kN, mp_delta;
    mpz_init(mp_kN); mpz_init(mp_delta);
    mpz_mul_ui(mp_kN, mpN, k);
    mpz_neg(mp_delta, mp_kN);

    int D_bits = (int)mpz_sizeinbase(mp_kN, 2);
    bool use_p2 = (mpz_fdiv_ui(mp_delta, 8) == 1);
    u128 kN_lo128 = mpz_get_u128(mp_kN);

    res.B = B;
    res.K = fb.odd_primes.size() + (use_p2 ? 1 : 0);
    res.k = k;

    auto [s, log2_aopt] = choose_cg_mitm_s_and_opt(D_bits, fb.odd_primes, use_p2, k_nearest);
    res.mitm_s = s;

    u64 lp_bound = std::min<u64>((u64)B * B - 1, (u64)pc.lp_mult * B);
    u64 lp2_bound = pc.use_2lp ? std::min<u64>(lp_bound * lp_bound, (u64)B * B * 256ULL) : 0;

    ClassGroupRelationStore store(mpN, mp_delta, fb.odd_primes, fb.roots, use_p2, lp_bound, lp2_bound, pc.use_2lp, k);
    BernsteinBatchSmoothGMP batcher(fb.odd_primes);
    size_t target_rels = res.K + 24;

    // Bowl-centered prime pool & exact U-bowl-scored s-tuple priority queue!
    // Samples primes around q_ideal = 2^(log2_aopt / s) so EVERY polynomial sits at the bottom of the c(a) bowl!
    const int m_primes = (int)fb.odd_primes.size();
    const double delta_f = use_p2 ? 2.0 : 1.0;
    const double mu2 = std::max(0.25, (double)(k_nearest * k_nearest) / 12.0);
    const int sL_int = std::min(8, (s + 1) >> 1);
    const double log2_c_b_base = std::log2(mu2 / delta_f) - 2.0 * (double)sL_int;
    const double log2_c_d_base = (double)D_bits - std::log2(4.0 * delta_f);
    const double log2_q_ideal = log2_aopt / (double)s;

    std::vector<u32> ordered_pool;
    ordered_pool.reserve((size_t)m_primes);
    for (int i = 0; i < m_primes; ++i) ordered_pool.push_back((u32)i);
    std::sort(ordered_pool.begin(), ordered_pool.end(), [&](u32 a_i, u32 b_i) {
        double da = std::fabs(std::log2((double)fb.odd_primes[a_i]) - log2_q_ideal);
        double db = std::fabs(std::log2((double)fb.odd_primes[b_i]) - log2_q_ideal);
        return (da != db) ? (da < db) : (a_i < b_i);
    });
    if (ordered_pool.size() > 96) ordered_pool.resize(96);
    const int P_sz = (int)ordered_pool.size();

    auto score_bowl = [&](double log2_a) -> double {
        double t1 = log2_c_b_base + log2_a;
        double t2 = log2_c_d_base - log2_a;
        double mx = std::max(t1, t2), mn = std::min(t1, t2);
        return mx + std::log2(1.0 + std::pow(2.0, mn - mx));
    };

    struct HeapItem {
        double score;
        u128 prod;
        std::vector<u32> pos; // indices into ordered_pool
        bool operator>(const HeapItem& o) const {
            if (score != o.score) return score > o.score;
            return pos > o.pos;
        }
    };
    std::priority_queue<HeapItem, std::vector<HeapItem>, std::greater<HeapItem>> pq;
    std::set<std::vector<u32>> seen_tuples;

    if (P_sz >= s) {
        std::vector<u32> init_pos(s);
        u128 prod = 1;
        double l2a = 0.0;
        for (int i = 0; i < s; ++i) {
            init_pos[i] = (u32)i;
            u32 p = fb.odd_primes[ordered_pool[i]];
            prod *= p;
            l2a += std::log2((double)p);
        }
        pq.push({score_bowl(l2a), prod, init_pos});
        seen_tuples.insert(init_pos);
    }

    int avg_bits_est = std::max(24, D_bits / 2 - sL_int);
    size_t batch_sz = std::max<size_t>(512, std::min<size_t>(16384, (batcher.P_bits / (size_t)avg_bits_est) + 256));

    std::vector<i128> buf_b;
    std::vector<u128> buf_c;
    std::vector<std::vector<u32>> buf_a_idxs;
    buf_b.reserve(batch_sz + 1024);
    buf_c.reserve(batch_sz + 1024);
    buf_a_idxs.reserve(batch_sz + 1024);

    std::vector<std::pair<u128, u128>> smooth_out;
    double cof_s = 0.0;
    double bit_sum = 0.0;

    auto flush_batch = [&]() {
        if (buf_c.empty()) return;
        batcher.extract_smooth_parts(buf_c, smooth_out);
        double tc0 = now_sec();
        SignedCGVec lhs;
        for (size_t i = 0; i < smooth_out.size(); ++i) {
            u128 u = smooth_out[i].first;
            u128 cof = smooth_out[i].second;
            bool ok_cof = (cof == 1) || (cof <= lp_bound) || (pc.use_2lp && cof <= lp2_bound);
            if (!ok_cof) continue;

            i128 b_val = buf_b[i];
            u128 c_val = buf_c[i];
            const auto& a_idxs = buf_a_idxs[i];

            lhs.e2 = use_p2 ? ((mod_i128_u64(b_val, 4) == 1) ? 1 : -1) : 0;
            lhs.exps.clear();
            lhs.exps.reserve(a_idxs.size());
            for (u32 idx : a_idxs) {
                u32 q = fb.odd_primes[idx];
                u64 b_mod_q = mod_i128_u64(b_val, q);
                lhs.exps.push_back({idx, (b_mod_q == fb.roots[idx]) ? 1 : -1});
            }

            // Dedup key = hash(c_val, |b_val|); equivalent form is (c_val, -b_val, a) => rhs_b = -b_val!
            u128 abs_b = (b_val < 0) ? (u128)(-b_val) : (u128)b_val;
            u64 dkey = (u64)c_val ^ (((u64)(c_val >> 64)) * 0x9e3779b97f4a7c15ULL);
            dkey ^= ((u64)abs_b * 0xbf58476d1ce4e5b9ULL) + (dkey << 6) + (dkey >> 2);
            store.add_relation(dkey, lhs, u, -b_val, cof);
            if (store.fulls.size() >= target_rels || store.has_direct_factor) break;
        }
        cof_s += now_sec() - tc0;
        buf_b.clear(); buf_c.clear(); buf_a_idxs.clear();
    };

    std::vector<u128> L_vec, R_vec, targets;
    int half_k = std::max(1, k_nearest / 2);
    int off_lo = -half_k;
    int off_hi = half_k + (k_nearest & 1);
    const u128 mask125 = ((u128)1 << 125) - 1;
    const u128 mask126 = ((u128)1 << 126) - 1;

    for (int attempt = 0; attempt < 5; ++attempt) {
        while (!pq.empty() && store.fulls.size() < target_rels && res.cands < max_cands && !store.has_direct_factor) {
            auto top = pq.top();
            pq.pop();
            u128 a_odd = top.prod;
            auto pos_tup = std::move(top.pos);

            for (int j = 0; j < s; ++j) {
                u32 nxt_p = pos_tup[j] + 1;
                if ((int)nxt_p < P_sz && (j == s - 1 || nxt_p < pos_tup[j + 1])) {
                    auto nxt_tup = pos_tup;
                    nxt_tup[j] = nxt_p;
                    if (seen_tuples.insert(nxt_tup).second) {
                        u32 p_old = fb.odd_primes[ordered_pool[pos_tup[j]]];
                        u32 p_new = fb.odd_primes[ordered_pool[nxt_p]];
                        if (a_odd / p_old <= ((u128)1 << 120) / p_new) {
                            u128 nxt_prod = (a_odd / p_old) * (u128)p_new;
                            double l2a = std::log2((double)nxt_prod);
                            pq.push({score_bowl(l2a), nxt_prod, std::move(nxt_tup)});
                        }
                    }
                }
            }

            // Half-modulus CRT: mod_M = 2 * a_odd (ALL odd b satisfy b^2 + kN === 0 mod 8 when -kN === 1 mod 8!)
            u128 mod_M = a_odd << 1;
            if (bit_length_u128(mod_M) >= 126) continue;
            ++res.polys;

            // Map pool positions back to sorted FB indices (required by SignedCGVec!)
            std::vector<u32> fb_idxs(s);
            for (int i = 0; i < s; ++i) fb_idxs[i] = ordered_pool[pos_tup[i]];
            std::sort(fb_idxs.begin(), fb_idxs.end());

            // Precompute inv_a_odd mod 2^128 via 7 Newton iterations for zero-division quotient!
            u128 inv_a_odd = 1;
            for (int it = 0; it < 7; ++it) inv_a_odd *= ((u128)2 - a_odd * inv_a_odd);

            // Build CRT basis mod 2*a_odd: B0 = a_odd (=== 1 mod 2, 0 mod a_odd),
            // basis[i] is EVEN (=== 0 mod 2, b_q mod q, 0 mod other q').
            u128 B0 = a_odd;
            std::vector<u128> basis;
            basis.reserve((size_t)s);
            for (u32 idx : fb_idxs) {
                u32 q = fb.odd_primes[idx];
                u32 bp = fb.roots[idx];
                u128 m_other = mod_M / q;
                u64 inv_m = modinv_u64((u64)(m_other % q), q);
                u64 coeff = (u64)(((u128)bp * inv_m) % q);
                basis.push_back(m_other * (u128)coeff);
            }

            // Fix sign of basis[s-1] to +1 inside R_vec (eliminates exact +-b duplicates!),
            // and place sL = min(8, (s+1)/2) free basis elements in L_vec!
            const size_t sL = (size_t)sL_int;
            const u128 half_M = mod_M >> 1;

            L_vec.assign(1, 0);
            for (size_t i = 0; i < sL; ++i) {
                u128 Bi = basis[i];
                size_t cur_n = L_vec.size();
                L_vec.resize(cur_n * 2);
                for (size_t j = 0; j < cur_n; ++j) {
                    u128 v = L_vec[j];
                    u128 vp = v + Bi; if (vp >= mod_M) vp -= mod_M;
                    u128 vm = (v >= Bi) ? (v - Bi) : (v + (mod_M - Bi));
                    L_vec[j] = vp;
                    L_vec[cur_n + j] = vm;
                }
            }
            u128 R0 = B0 + basis[s - 1];
            if (R0 >= mod_M) R0 -= mod_M;
            R_vec.assign(1, R0);
            for (size_t i = sL; i + 1 < (size_t)s; ++i) {
                u128 Bi = basis[i];
                size_t cur_n = R_vec.size();
                R_vec.resize(cur_n * 2);
                for (size_t j = 0; j < cur_n; ++j) {
                    u128 v = R_vec[j];
                    u128 vp = v + Bi; if (vp >= mod_M) vp -= mod_M;
                    u128 vm = (v >= Bi) ? (v - Bi) : (v + (mod_M - Bi));
                    R_vec[j] = vp;
                    R_vec[cur_n + j] = vm;
                }
            }

            std::sort(L_vec.begin(), L_vec.end());
            targets.resize(R_vec.size());
            for (size_t i = 0; i < R_vec.size(); ++i) {
                targets[i] = (R_vec[i] == 0) ? 0 : (mod_M - R_vec[i]);
            }
            std::sort(targets.begin(), targets.end());

            const size_t nL = L_vec.size();
            size_t ptr = 0;
            for (u128 targ : targets) {
                while (ptr < nL && L_vec[ptr] < targ) ++ptr;
                for (int off = off_lo; off < off_hi; ++off) {
                    size_t idx = (size_t)((i64)ptr + off + (i64)nL) % nL;
                    u128 lv = L_vec[idx];
                    u128 b_u = (lv >= targ) ? (lv - targ) : (lv + (mod_M - targ));
                    i128 b_s = (b_u > half_M) ? -(i128)(mod_M - b_u) : (i128)b_u;

                    // Exact zero-division 2-adic positive quotient c = (b^2 + kN) / (4*a)!
                    u128 abs_b = (b_s < 0) ? (u128)(-b_s) : (u128)b_s;
                    u128 T_mod = abs_b * abs_b + kN_lo128;
                    u128 c_val = use_p2 ? (((T_mod >> 3) * inv_a_odd) & mask125)
                                        : (((T_mod >> 2) * inv_a_odd) & mask126);
                    if (c_val == 0) continue;

                    buf_b.push_back(b_s);
                    buf_c.push_back(c_val);
                    buf_a_idxs.push_back(fb_idxs);
                    bit_sum += (double)bit_length_u128(c_val);
                    ++res.cands;
                }
            }

            if (buf_c.size() >= batch_sz) flush_batch();
        }

        if (store.fulls.size() < target_rels && !store.has_direct_factor) flush_batch();

        auto sres = store.solve_seysen_gf2();
        res.t_la += sres.la_s;
        if (sres.found) {
            res.found = true;
            res.p_str = sres.p_str;
            res.q_str = sres.q_str;
            break;
        }
        if (res.cands >= max_cands || pq.empty()) break;
        target_rels += 24;
    }

    res.fulls = store.fulls.size();
    res.direct_fulls = store.n_direct_fulls;
    res.lp1_partials = store.n_1lp_partials;
    res.lp2_partials = store.n_2lp_partials;
    res.lp_combined = store.n_lp_combined;
    res.avg_cand_bits = bit_sum / (double)std::max<size_t>(1, res.cands);
    res.t_main = batcher.total_tree_s + batcher.setup_s;
    res.t_cof = cof_s;
    res.t_total = now_sec() - t0;

    mpz_clear(mp_kN); mpz_clear(mp_delta);
    return res;
}

// =============================================================================
// 5. Engine 2B: Native QS-MITM-CRT + Bernstein (Multi-Limb up to 160b+)
// =============================================================================

int choose_qs_mitm_s(int kN_bits, const std::vector<u32>& odd_primes, const std::vector<u32>& roots, bool use_mod8, int k_nearest) {
    std::vector<u32> valid_p;
    for (size_t i = 0; i < odd_primes.size(); ++i) if (roots[i] != 0) valid_p.push_back(odd_primes[i]);
    double half_bits = kN_bits * 0.5;
    int best_s = 4;
    double best_log2_c = 1e18;
    double log2_a = use_mod8 ? 3.0 : 0.0;
    int max_s = std::min<int>((int)valid_p.size(), 15);
    double k_shift = std::log2(std::max(1.0, k_nearest * 0.5));

    for (int s = 1; s <= max_s; ++s) {
        log2_a += std::log2((double)valid_p[s - 1]);
        if (log2_a > 105.0) break;
        int s_eff = s + (use_mod8 ? 2 : 0);
        if ((s_eff / 2) > 9) break;
        if (s < 3) continue;
        double log2_t1 = half_bits - 0.5 * s_eff + k_shift;
        double log2_t2 = log2_a + 3.0 - (s_eff + 2) + 2.0 * k_shift;
        double mx = std::max(log2_t1, log2_t2);
        double mn = std::min(log2_t1, log2_t2);
        double log2_c = mx + std::log2(1.0 + std::pow(2.0, mn - mx));
        if (log2_c < best_log2_c) {
            best_log2_c = log2_c;
            best_s = s;
        }
    }
    return best_s;
}

SubexpResult factor_qs_mitm_bernstein(
    const mpz_t mpN,
    u32 B_override = 0,
    int k_nearest = 4,
    size_t max_cands = 8000000,
    int lp2_override = 0
) {
    double t0 = now_sec();
    SubexpResult res;
    res.method = "QS-MITM-CRT+Bernstein";

    int bits = (int)mpz_sizeinbase(mpN, 2);
    auto [k, dir] = choose_ks_mpz(mpN, true);
    if (!dir.empty()) {
        mpz_t mf, mq; mpz_init_set_str(mf, dir.c_str(), 10); mpz_init(mq);
        mpz_divexact(mq, mpN, mf);
        if (mpz_cmp(mf, mq) > 0) mpz_swap(mf, mq);
        res.found = true; res.p_str = mpz_to_str(mf); res.q_str = mpz_to_str(mq);
        mpz_clear(mf); mpz_clear(mq); res.t_total = now_sec() - t0; return res;
    }

    auto pc = choose_params(bits, "mitm", lp2_override);
    res.used_2lp = pc.use_2lp;
    u32 B = B_override ? B_override : pc.B;
    auto fb = build_fb_qs_mpz(mpN, k, B);
    if (fb.direct_factor > 1) {
        mpz_t mf, mq; mpz_init_set_ui(mf, fb.direct_factor); mpz_init(mq);
        mpz_divexact(mq, mpN, mf);
        if (mpz_cmp(mf, mq) > 0) mpz_swap(mf, mq);
        res.found = true; res.p_str = mpz_to_str(mf); res.q_str = mpz_to_str(mq);
        mpz_clear(mf); mpz_clear(mq); res.t_total = now_sec() - t0; return res;
    }

    res.B = B; res.K = fb.odd_primes.size(); res.k = k;

    mpz_t mp_kN, mp_sqrt;
    mpz_init(mp_kN); mpz_init(mp_sqrt);
    mpz_mul_ui(mp_kN, mpN, k);
    mpz_sqrt(mp_sqrt, mp_kN);

    int kN_bits = (int)mpz_sizeinbase(mp_kN, 2);
    u128 sqrt_kN = mpz_get_u128(mp_sqrt);
    u128 kN_lo128 = mpz_get_u128(mp_kN);
    bool use_mod8 = (mpz_get_ui(mp_kN) & 7ULL) == 1ULL;

    int s = choose_qs_mitm_s(kN_bits, fb.odd_primes, fb.roots, use_mod8, k_nearest);
    res.mitm_s = s;

    u64 lp_bound = std::min<u64>((u64)B * B - 1, (u64)pc.lp_mult * B);
    u64 lp2_bound = pc.use_2lp ? std::min<u64>(lp_bound * lp_bound, (u64)B * B * 256ULL) : 0;
    RelationStore256 store(mpN, fb.odd_primes, lp_bound, lp2_bound, pc.use_2lp);
    BernsteinBatchSmoothGMP batcher(fb.odd_primes);
    size_t target_rels = fb.odd_primes.size() + 26;

    std::vector<u32> valid;
    for (size_t i = 0; i < fb.odd_primes.size(); ++i) if (fb.roots[i] != 0) valid.push_back((u32)i);
    const int m_valid = (int)valid.size();

    struct HeapItem {
        u128 prod;
        std::vector<u32> pos;
        bool operator>(const HeapItem& o) const {
            if (prod != o.prod) return prod > o.prod;
            return pos > o.pos;
        }
    };
    std::priority_queue<HeapItem, std::vector<HeapItem>, std::greater<HeapItem>> pq;
    std::set<std::vector<u32>> seen_tuples;

    if (m_valid >= s) {
        std::vector<u32> init_pos(s);
        u128 init_prod = 1;
        for (int i = 0; i < s; ++i) { init_pos[i] = (u32)i; init_prod *= fb.odd_primes[valid[i]]; }
        pq.push({init_prod, init_pos});
        seen_tuples.insert(init_pos);
    }

    int avg_bits_est = std::max(24, kN_bits / 2 - (s / 2));
    size_t batch_sz = std::max<size_t>(512, std::min<size_t>(16384, (batcher.P_bits / (size_t)avg_bits_est) + 256));

    std::vector<u128> buf_b, buf_c;
    std::vector<u8> buf_sign;
    std::vector<std::vector<u32>> buf_a_idxs;
    buf_b.reserve(batch_sz + 1024); buf_c.reserve(batch_sz + 1024);
    buf_sign.reserve(batch_sz + 1024); buf_a_idxs.reserve(batch_sz + 1024);

    std::vector<std::pair<u128, u128>> smooth_out;
    double cof_s = 0.0;
    double bit_sum = 0.0;

    auto factor_u128_smooth = [&](u128 val, u16& e2_out, std::vector<std::pair<u32, u16>>& exps_out) -> bool {
        exps_out.clear();
        if (val == 0) return false;
        int tz = ctz_u128(val);
        e2_out = (u16)tz;
        u128 rem = val >> tz;
        if (rem == 1) return true;
        const size_t K = fb.odd_primes.size();
        for (size_t i = 0; i < K; ++i) {
            u32 p = fb.odd_primes[i];
            if ((u128)p * p > rem) break;
            if (rem % p == 0) {
                u16 e = 0;
                do { rem /= p; ++e; } while (rem % p == 0);
                exps_out.push_back({(u32)i, e});
                if (rem == 1) return true;
            }
        }
        if (rem > 1) {
            if (rem > fb.odd_primes.back()) return false;
            u32 r32 = (u32)rem;
            auto it = std::lower_bound(fb.odd_primes.begin(), fb.odd_primes.end(), r32);
            if (it != fb.odd_primes.end() && *it == r32) {
                exps_out.push_back({(u32)(it - fb.odd_primes.begin()), 1});
                return true;
            }
            return false;
        }
        return true;
    };

    auto flush_batch = [&]() {
        if (buf_c.empty()) return;
        batcher.extract_smooth_parts(buf_c, smooth_out);
        double tc0 = now_sec();
        u16 extra_e2 = use_mod8 ? 3 : 0;
        std::vector<std::pair<u32, u16>> exps, extra_exps;
        for (size_t i = 0; i < smooth_out.size(); ++i) {
            u128 u = smooth_out[i].first;
            u128 cof = smooth_out[i].second;
            u64 L1 = 1, L2 = 1;
            if (cof == 1) {
            } else if (cof <= lp_bound) {
                u64 c64 = (u64)cof;
                if (store.check_gcd_u64(c64)) break;
                if (c64 >= (u64)B * B && !is_prime_u64(c64)) continue;
                L1 = c64;
            } else if (pc.use_2lp && cof <= lp2_bound) {
                u64 c64 = (u64)cof;
                if (is_prp2_u64(c64)) continue;
                u64 f = split_composite_u64(c64, 2048);
                if (f <= 1 || f >= c64) continue;
                u64 f2 = c64 / f;
                if (f > lp_bound || f2 > lp_bound) continue;
                if ((f >= (u64)B * B && !is_prime_u64(f)) || (f2 >= (u64)B * B && !is_prime_u64(f2))) continue;
                if (store.check_gcd_u64(f) || store.check_gcd_u64(f2)) break;
                L1 = f; L2 = f2;
            } else continue;

            u16 e2 = 0;
            if (!factor_u128_smooth(u, e2, exps)) continue;
            e2 = (u16)(e2 + extra_e2);
            extra_exps.clear();
            for (u32 idx : buf_a_idxs[i]) extra_exps.push_back({idx, 1});
            std::sort(extra_exps.begin(), extra_exps.end());
            add_sparse_exps_u32(exps, extra_exps);
            store.add_factored_relation(U256::from_u128(buf_b[i]), buf_sign[i], e2, std::move(exps), L1, L2);
            if (store.fulls.size() >= target_rels || !store.direct_factor.is_zero()) break;
        }
        cof_s += now_sec() - tc0;
        buf_b.clear(); buf_sign.clear(); buf_c.clear(); buf_a_idxs.clear();
    };

    std::vector<u128> L_vec, R_vec, targets;
    int half_k = std::max(1, k_nearest / 2);
    int off_lo = -half_k, off_hi = half_k + (k_nearest & 1);

    while (!pq.empty() && store.fulls.size() < target_rels && res.cands < max_cands && store.direct_factor.is_zero()) {
        auto top = pq.top(); pq.pop();
        u128 a_odd = top.prod;
        auto pos_tup = std::move(top.pos);

        for (int j = 0; j < s; ++j) {
            u32 nxt_p = pos_tup[j] + 1;
            if ((int)nxt_p < m_valid && (j == s - 1 || nxt_p < pos_tup[j + 1])) {
                auto nxt_tup = pos_tup; nxt_tup[j] = nxt_p;
                if (seen_tuples.insert(nxt_tup).second) {
                    u32 p_old = fb.odd_primes[valid[pos_tup[j]]];
                    u32 p_new = fb.odd_primes[valid[nxt_p]];
                    if (a_odd / p_old <= ((u128)1 << 120) / p_new) {
                        pq.push({(a_odd / p_old) * (u128)p_new, std::move(nxt_tup)});
                    }
                }
            }
        }

        std::vector<u32> p_idxs(s);
        for (int i = 0; i < s; ++i) p_idxs[i] = valid[pos_tup[i]];
        u128 a = use_mod8 ? (a_odd << 3) : a_odd;
        if (bit_length_u128(a) >= 125) continue;
        ++res.polys;

        u128 inv_a_odd = 1;
        for (int it = 0; it < 7; ++it) inv_a_odd *= ((u128)2 - a_odd * inv_a_odd);

        std::vector<u128> basis;
        basis.reserve(s + 2);
        u128 B0 = 0;
        if (use_mod8) {
            u64 inv_a8 = modinv_u64((u64)(a_odd & 7), 8);
            u128 unit8 = (a_odd * inv_a8) % a;
            B0 = (4 * unit8) % a;
            basis.push_back(unit8);
            basis.push_back((2 * unit8) % a);
        }
        for (u32 idx : p_idxs) {
            u32 q = fb.odd_primes[idx];
            u32 r = fb.roots[idx];
            u128 m_other = a / q;
            u64 inv_m = modinv_u64((u64)(m_other % q), q);
            u64 coeff = (u64)(((u128)r * inv_m) % q);
            basis.push_back(m_other * (u128)coeff);
        }

        const size_t s_eff = basis.size(), sL = s_eff / 2;
        const u128 half_a = a >> 1;

        L_vec.assign(1, 0);
        for (size_t i = 0; i < sL; ++i) {
            u128 Bi = basis[i];
            size_t cn = L_vec.size(); L_vec.resize(cn * 2);
            for (size_t j = 0; j < cn; ++j) {
                u128 v = L_vec[j];
                u128 vp = v + Bi; if (vp >= a) vp -= a;
                u128 vm = (v >= Bi) ? (v - Bi) : (v + (a - Bi));
                L_vec[j] = vp; L_vec[cn + j] = vm;
            }
        }
        R_vec.assign(1, B0);
        for (size_t i = sL; i < s_eff; ++i) {
            u128 Bi = basis[i];
            size_t cn = R_vec.size(); R_vec.resize(cn * 2);
            for (size_t j = 0; j < cn; ++j) {
                u128 v = R_vec[j];
                u128 vp = v + Bi; if (vp >= a) vp -= a;
                u128 vm = (v >= Bi) ? (v - Bi) : (v + (a - Bi));
                R_vec[j] = vp; R_vec[cn + j] = vm;
            }
        }

        std::sort(L_vec.begin(), L_vec.end());
        u128 t_mod = sqrt_kN % a;
        targets.resize(R_vec.size());
        for (size_t i = 0; i < R_vec.size(); ++i) {
            u128 r = R_vec[i];
            targets[i] = (t_mod >= r) ? (t_mod - r) : (t_mod + (a - r));
        }
        std::sort(targets.begin(), targets.end());

        const size_t nL = L_vec.size();
        size_t ptr = 0;
        for (u128 targ : targets) {
            while (ptr < nL && L_vec[ptr] < targ) ++ptr;
            for (int off = off_lo; off < off_hi; ++off) {
                size_t idx = (size_t)((i64)ptr + off + (i64)nL) % nL;
                u128 lv = L_vec[idx];
                u128 du = (lv >= targ) ? (lv - targ) : (lv + (a - targ));
                i128 delta = (du > half_a) ? -(i128)(a - du) : (i128)du;
                i128 bs = (i128)sqrt_kN + delta;
                if (bs <= 0) continue;
                u128 b = (u128)bs;

                u128 T_mod = b * b - kN_lo128;
                i128 cs = use_mod8 ? (((i128)(((T_mod >> 3) * inv_a_odd) << 3)) >> 3)
                                   : (i128)(T_mod * inv_a_odd);
                if (cs == 0) continue;
                u8 sgn = (cs < 0) ? 1 : 0;
                u128 ac = (cs < 0) ? (u128)(-cs) : (u128)cs;

                buf_b.push_back(b); buf_sign.push_back(sgn);
                buf_c.push_back(ac); buf_a_idxs.push_back(p_idxs);
                bit_sum += (double)bit_length_u128(ac);
                ++res.cands;
            }
        }
        if (buf_c.size() >= batch_sz) flush_batch();
    }
    if (store.fulls.size() < target_rels && store.direct_factor.is_zero()) flush_batch();

    auto la = store.solve_gf2();
    res.found = la.found; res.p_str = la.p_str; res.q_str = la.q_str;
    res.fulls = store.fulls.size(); res.direct_fulls = store.n_direct_fulls;
    res.lp1_partials = store.n_1lp_partials; res.lp2_partials = store.n_2lp_partials;
    res.lp_combined = store.n_lp_combined;
    res.avg_cand_bits = bit_sum / (double)std::max<size_t>(1, res.cands);
    res.t_main = batcher.total_tree_s + batcher.setup_s;
    res.t_cof = cof_s;
    res.t_la = la.la_s;
    res.t_total = now_sec() - t0;

    mpz_clear(mp_kN); mpz_clear(mp_sqrt);
    return res;
}

// =============================================================================
// 6. Shared L1-Cache-Blocked Bucket Byte Sieve + FastMod32 Multi-Limb Trial Div
//    (Used by both 256-bit Hensel-MPQS and 256-bit Multi-Threaded Gray-Code SIQS!)
// =============================================================================

struct FastMod32 {
    u32 p;
    u64 m;
    static FastMod32 make(u32 d) { return {d, (~0ULL / d) + 1}; }
    inline u32 rem(u32 n) const { return (u32)(((u128)(m * n) * p) >> 64); }
};

// 4-byte packed bucket entry: top 14 bits = 16 KB block offset [0..16383], low 18 bits = rel_idx [0..262143]
struct SieveWorkspace {
    std::vector<u8> block_buf;
    std::vector<u32> next1, next2;
    std::vector<std::vector<u32>> buckets;
    std::vector<u32> hits;
    std::vector<u32> hit_bp_pool; // flat matched large-prime indices (>= bucket_p_idx) per hit
    std::vector<u32> hit_bp_off;  // hit_bp_off[h] .. hit_bp_off[h+1] slices hit_bp_pool!
    std::vector<u16> blk_hits;
    std::vector<u16> surv_slot;
    std::vector<std::vector<u32>> blk_bp_lists;
    std::vector<std::pair<u32, u16>> exps_buf;
    std::vector<u8> sub_init;     // per-4KB-subblock overflow-free SWAR MSB init values!
};

// 16 KB L1-cache-blocked byte sieve with 4 KB sub-block parabolic log thresholds,
// 4-byte bucket sieving (p >= 16384, up to 262,144 bucketed primes),
// ALWAYS-ON 8-byte SWAR MSB scan (zero u8 wraparound!), and L1-hot survivor tagging!
void sieve_poly_bucketed(
    u32 M,
    const std::vector<u32>& primes,
    const std::vector<u8>& log_w,
    const std::vector<u32>& soln1,
    const std::vector<u32>& soln2,
    size_t start_p_idx,
    size_t bucket_p_idx, // first index with primes[i] >= 16384
    size_t size_p_idx,   // first index with primes[i] >= 2*M
    const std::vector<u8>& sub_init,
    SieveWorkspace& ws
) {
    ws.hits.clear();
    ws.hit_bp_pool.clear();
    ws.hit_bp_off.clear();
    ws.hit_bp_off.push_back(0);

    const u32 size = 2 * M;
    const size_t K = primes.size();
    constexpr u32 BLOCK_SZ = 16384;
    constexpr u32 SUB_SZ = 4096;
    const u32 n_blocks = (size + BLOCK_SZ - 1) >> 14;
    ws.block_buf.resize(BLOCK_SZ);
    if (ws.surv_slot.empty()) ws.surv_slot.assign(BLOCK_SZ, 0xFFFFU);

    // Prepare running offsets for small primes (< 16384)
    const bool has_buckets = (bucket_p_idx < K) && (K - bucket_p_idx < 262144);
    const size_t eff_bucket_idx = has_buckets ? bucket_p_idx : K;
    ws.next1.resize(eff_bucket_idx);
    ws.next2.resize(eff_bucket_idx);
    for (size_t i = start_p_idx; i < eff_bucket_idx; ++i) {
        ws.next1[i] = soln1[i];
        ws.next2[i] = soln2[i];
    }

    // Bucket-sieve large primes (p >= 16384) into per-16KB-block packed u32 lists ONCE per polynomial!
    if (has_buckets) {
        if (ws.buckets.size() < n_blocks) ws.buckets.resize(n_blocks);
        for (u32 b = 0; b < n_blocks; ++b) ws.buckets[b].clear();

        const size_t mid_idx = std::min(K, std::max(bucket_p_idx, size_p_idx));
        const u32* __restrict pr = primes.data();
        const u32* __restrict s1p = soln1.data();
        const u32* __restrict s2p = soln2.data();

        // Loop 1: 16384 <= p < 2*M (multiple hits per polynomial)
        for (size_t i = bucket_p_idx; i < mid_idx; ++i) {
            const u32 p = pr[i];
            const u32 rel = (u32)(i - bucket_p_idx);
            u32 s1 = s1p[i];
            if (s1 < size) {
                for (u32 pos = s1; pos < size; pos += p) {
                    ws.buckets[pos >> 14].push_back(((pos & 16383U) << 18) | rel);
                }
            }
            u32 s2 = s2p[i];
            if (s2 < size) {
                for (u32 pos = s2; pos < size; pos += p) {
                    ws.buckets[pos >> 14].push_back(((pos & 16383U) << 18) | rel);
                }
            }
        }
        // Loop 2: p >= 2*M (at most ONE hit per root! Branch-lean!)
        for (size_t i = mid_idx; i < K; ++i) {
            const u32 rel = (u32)(i - bucket_p_idx);
            u32 s1 = s1p[i];
            if (s1 < size) ws.buckets[s1 >> 14].push_back(((s1 & 16383U) << 18) | rel);
            u32 s2 = s2p[i];
            if (s2 < size) ws.buckets[s2 >> 14].push_back(((s2 & 16383U) << 18) | rel);
        }
    }

    const u8* __restrict lw_bucket = has_buckets ? (log_w.data() + bucket_p_idx) : nullptr;
    const u32* __restrict pr = primes.data();
    const u8* __restrict lwp = log_w.data();

    for (u32 bi = 0; bi < n_blocks; ++bi) {
        const u32 blk_start = bi << 14;
        const u32 blk_len = std::min(BLOCK_SZ, size - blk_start);
        u8* __restrict blk = ws.block_buf.data();

        // Initialize four 4 KB sub-blocks with tight parabolic threshold offsets!
        for (u32 sub = 0; sub < 4; ++sub) {
            u32 off = sub * SUB_SZ;
            if (off >= blk_len) break;
            u32 len = std::min(SUB_SZ, blk_len - off);
            std::memset(blk + off, sub_init[bi * 4 + sub], len);
        }

        for (size_t i = start_p_idx; i < eff_bucket_idx; ++i) {
            const u32 p = pr[i];
            const u8 w = lwp[i];
            u32 s1 = ws.next1[i];
            u32 s2 = ws.next2[i];

            if (s1 < blk_len) {
                u32 pos = s1;
                if (p < 2048) {
                    const u32 p4 = p << 2;
                    const u32 lim = (blk_len > p4) ? (blk_len - p4) : 0;
                    while (pos < lim) {
                        blk[pos] = (u8)(blk[pos] + w);
                        blk[pos + p] = (u8)(blk[pos + p] + w);
                        blk[pos + (p << 1)] = (u8)(blk[pos + (p << 1)] + w);
                        blk[pos + p * 3] = (u8)(blk[pos + p * 3] + w);
                        pos += p4;
                    }
                }
                while (pos < blk_len) { blk[pos] = (u8)(blk[pos] + w); pos += p; }
                ws.next1[i] = pos - blk_len;
            } else if (s1 != UINT32_MAX) {
                ws.next1[i] = s1 - blk_len;
            }

            if (s2 < blk_len) {
                u32 pos = s2;
                if (p < 2048) {
                    const u32 p4 = p << 2;
                    const u32 lim = (blk_len > p4) ? (blk_len - p4) : 0;
                    while (pos < lim) {
                        blk[pos] = (u8)(blk[pos] + w);
                        blk[pos + p] = (u8)(blk[pos + p] + w);
                        blk[pos + (p << 1)] = (u8)(blk[pos + (p << 1)] + w);
                        blk[pos + p * 3] = (u8)(blk[pos + p * 3] + w);
                        pos += p4;
                    }
                }
                while (pos < blk_len) { blk[pos] = (u8)(blk[pos] + w); pos += p; }
                ws.next2[i] = pos - blk_len;
            } else if (s2 != UINT32_MAX) {
                ws.next2[i] = s2 - blk_len;
            }
        }

        // Apply bucketed large-prime hits for this 16 KB L1-hot block
        if (has_buckets) {
            for (u32 entry : ws.buckets[bi]) {
                u32 off = entry >> 18;
                blk[off] = (u8)(blk[off] + lw_bucket[entry & 0x3FFFFU]);
            }
        }

        // 8-byte SWAR MSB scan (ALWAYS active & overflow-free!)
        ws.blk_hits.clear();
        const u32 nwords = blk_len >> 3;
        const u64* wptr = reinterpret_cast<const u64*>(blk);
        for (u32 wi = 0; wi < nwords; ++wi) {
            u64 w = wptr[wi] & 0x8080808080808080ULL;
            if (__builtin_expect(w != 0, 0)) {
                u32 base_off = wi << 3;
                while (w) {
                    int bit = __builtin_ctzll(w);
                    w &= (w - 1);
                    ws.blk_hits.push_back((u16)(base_off + (u32)(bit >> 3)));
                }
            }
        }
        for (u32 off = nwords << 3; off < blk_len; ++off) {
            if (blk[off] & 0x80U) ws.blk_hits.push_back((u16)off);
        }

        const size_t nh = ws.blk_hits.size();
        if (nh == 0) continue;

        if (!has_buckets) {
            for (u16 off : ws.blk_hits) {
                ws.hits.push_back(blk_start + off);
                ws.hit_bp_off.push_back((u32)ws.hit_bp_pool.size());
            }
        } else {
            if (ws.blk_bp_lists.size() < nh) ws.blk_bp_lists.resize(nh);
            for (size_t h = 0; h < nh; ++h) {
                ws.surv_slot[ws.blk_hits[h]] = (u16)h;
                ws.blk_bp_lists[h].clear();
            }
            for (u32 entry : ws.buckets[bi]) {
                u16 slot = ws.surv_slot[entry >> 18];
                if (__builtin_expect(slot != 0xFFFFU, 0)) {
                    ws.blk_bp_lists[slot].push_back((u32)(bucket_p_idx + (entry & 0x3FFFFU)));
                }
            }
            for (size_t h = 0; h < nh; ++h) {
                ws.surv_slot[ws.blk_hits[h]] = 0xFFFFU;
                ws.hits.push_back(blk_start + ws.blk_hits[h]);
                for (u32 pidx : ws.blk_bp_lists[h]) ws.hit_bp_pool.push_back(pidx);
                ws.hit_bp_off.push_back((u32)ws.hit_bp_pool.size());
            }
        }
    }
}

inline void build_subblock_inits(
    u32 M,
    const U256& a_val,
    const I256& b_cur,
    const I256& c_i256,
    double log_scale,
    int fudge_scaled,
    std::vector<u8>& sub_init_out,
    double& avg_bits_out
) {
    constexpr u32 SUB_SZ = 4096;
    const u32 size = 2 * M;
    const u32 n_subs = (size + SUB_SZ - 1) >> 12;
    sub_init_out.resize(n_subs);
    const int c_bits = c_i256.mag.bit_length();

    int prev_bits = eval_Q_i256(a_val, b_cur, c_i256, -(i64)M).mag.bit_length();
    double sum_b = 0.0;
    for (u32 s = 0; s < n_subs; ++s) {
        i64 x_lo = (i64)(s * SUB_SZ) - (i64)M;
        i64 x_hi = std::min<i64>((i64)M, x_lo + (i64)SUB_SZ);
        int hi_bits = eval_Q_i256(a_val, b_cur, c_i256, x_hi).mag.bit_length();
        int sb_bits = std::max(prev_bits, hi_bits);
        if (x_lo <= 0 && 0 <= x_hi) sb_bits = std::max(sb_bits, c_bits);
        sb_bits = std::max(sb_bits, 2);
        int th = std::clamp((int)std::llround((double)sb_bits * log_scale) - fudge_scaled, 4, 124);
        sub_init_out[s] = (u8)(128 - th);
        sum_b += (double)sb_bits;
        prev_bits = hi_bits;
    }
    avg_bits_out = sum_b / (double)std::max<u32>(1, n_subs);
}

// Fast multi-limb (U256 -> u128 -> u64) BUCKET-ASSISTED survivor trial division!
// Scans ONLY small primes (< bucket_p_idx, ~1700 primes max) + the 0..4 exact bucket-matched large primes!
inline bool fast_trial_divide_u256(
    u32 pos,
    U256 aval,
    const std::vector<u32>& odd_primes,
    const std::vector<FastMod32>& fmods,
    const std::vector<u32>& soln1,
    const std::vector<u32>& soln2,
    size_t start_p_idx,
    size_t small_end_idx, // == bucket_p_idx when bucketed, else K
    const u32* bp_ptr,
    size_t bp_len,
    const std::vector<u32>* extra_a_idxs,
    u64 max_cof_bound,
    u16& e2_out,
    std::vector<std::pair<u32, u16>>& exps_out,
    u64& cof_out
) {
    exps_out.clear();
    int tz = aval.ctz();
    e2_out = (u16)tz;
    aval.shr_inplace(tz);
    if (aval.fits_u64() && aval.w[0] == 1) { cof_out = 1; return true; }

    // 1. Direct check on skipped tiny primes (< start_p_idx)
    for (size_t i = 0; i < start_p_idx; ++i) {
        u32 p = odd_primes[i];
        if (aval.rem_u32(p) == 0) {
            u16 e = 0;
            do { aval.div_u32_inplace(p); ++e; } while (aval.rem_u32(p) == 0);
            exps_out.push_back({(u32)i, e});
            if (aval.fits_u64() && aval.w[0] == 1) { cof_out = 1; return true; }
        }
    }

    size_t i = start_p_idx;

    // 2. Small primes (< small_end_idx): U256 loop while > 2^128
    while (!aval.fits_u128() && i < small_end_idx) {
        u32 p = odd_primes[i];
        u32 s1 = soln1[i], s2 = soln2[i];
        bool match = false;
        if (s1 == UINT32_MAX) {
            match = (aval.rem_u32(p) == 0);
        } else {
            u32 r = fmods[i].rem(pos);
            match = (r == s1 || r == s2);
        }
        if (match) {
            u16 e = 0;
            while (aval.rem_u32(p) == 0) { aval.div_u32_inplace(p); ++e; }
            if (e) {
                exps_out.push_back({(u32)i, e});
                if (aval.fits_u64() && aval.w[0] == 1) { cof_out = 1; return true; }
            }
        }
        ++i;
    }

    // 3. Fast u128 register loop for remaining small primes (< small_end_idx)
    if (aval.fits_u128()) {
        u128 rem = aval.lo128();
        for (; i < small_end_idx; ++i) {
            u32 p = odd_primes[i];
            if ((u128)p * p > rem) break;
            u32 s1 = soln1[i], s2 = soln2[i];
            if (s1 == UINT32_MAX) {
                if (rem % p == 0) {
                    u16 e = 0;
                    do { rem /= p; ++e; } while (rem % p == 0);
                    exps_out.push_back({(u32)i, e});
                    if (rem == 1) { cof_out = 1; return true; }
                }
                continue;
            }
            u32 r = fmods[i].rem(pos);
            if (r == s1 || r == s2) {
                u16 e = 0;
                while (rem % p == 0) { rem /= p; ++e; }
                if (e) {
                    exps_out.push_back({(u32)i, e});
                    if (rem == 1) { cof_out = 1; return true; }
                }
            }
        }
        aval = U256::from_u128(rem);
    }

    // 4. Directly divide the 0..4 exact bucket-matched large primes (>= small_end_idx, already sorted!)
    for (size_t b = 0; b < bp_len; ++b) {
        u32 pidx = bp_ptr[b];
        u32 p = odd_primes[pidx];
        u16 e = 0;
        if (aval.fits_u128()) {
            u128 rem = aval.lo128();
            while (rem % p == 0) { rem /= p; ++e; }
            aval = U256::from_u128(rem);
        } else {
            while (aval.rem_u32(p) == 0) { aval.div_u32_inplace(p); ++e; }
        }
        if (e) {
            if (!exps_out.empty() && exps_out.back().first == pidx) exps_out.back().second += e;
            else exps_out.push_back({pidx, e});
            if (aval.fits_u64() && aval.w[0] == 1) { cof_out = 1; return true; }
        }
    }

    // 5. Edge-case safety: any SIQS `a` prime with index >= small_end_idx (since soln1==UINT32_MAX skipped bucket)
    if (extra_a_idxs) {
        for (u32 pidx : *extra_a_idxs) {
            if (pidx < small_end_idx) continue;
            u32 p = odd_primes[pidx];
            u16 e = 0;
            while (aval.rem_u32(p) == 0) { aval.div_u32_inplace(p); ++e; }
            if (e) {
                add_sparse_exps_u32(exps_out, {{pidx, e}});
                if (aval.fits_u64() && aval.w[0] == 1) { cof_out = 1; return true; }
            }
        }
    }

    if (!aval.fits_u64()) return false;
    u64 rem64 = aval.w[0];
    // Handle case where remaining prime factor sits in [odd_primes[small_end_idx-1], B] after early p*p > rem break
    if (rem64 <= odd_primes.back()) {
        u32 r32 = (u32)rem64;
        auto it = std::lower_bound(odd_primes.begin(), odd_primes.end(), r32);
        if (it != odd_primes.end() && *it == r32) {
            u32 pidx = (u32)(it - odd_primes.begin());
            add_sparse_exps_u32(exps_out, {{pidx, 1}});
            cof_out = 1;
            return true;
        }
    }
    if (rem64 > max_cof_bound) return false;
    cof_out = rem64;
    return true;
}

// =============================================================================
// 7. Engine 2C: Multi-Limb Hensel-Lifted MPQS (a = q^2, 40b -> 192+ bits!)
// =============================================================================

SubexpResult factor_mpqs_native(
    const mpz_t mpN,
    u32 B_override = 0,
    u32 M_override = 0,
    size_t max_polys = 60000,
    int lp2_override = 0
) {
    double t0 = now_sec();
    SubexpResult res;
    res.method = "MPQS(Hensel)+Sieve";

    int bits = (int)mpz_sizeinbase(mpN, 2);
    auto [k, dir] = choose_ks_mpz(mpN, false);
    if (!dir.empty()) {
        mpz_t mf, mq; mpz_init_set_str(mf, dir.c_str(), 10); mpz_init(mq);
        mpz_divexact(mq, mpN, mf);
        if (mpz_cmp(mf, mq) > 0) mpz_swap(mf, mq);
        res.found = true; res.p_str = mpz_to_str(mf); res.q_str = mpz_to_str(mq);
        mpz_clear(mf); mpz_clear(mq); res.t_total = now_sec() - t0; return res;
    }

    auto pc = choose_params(bits, "mpqs", lp2_override);
    res.used_2lp = pc.use_2lp;
    u32 B = B_override ? B_override : pc.B;
    u32 M = M_override ? M_override : pc.sieve_M;

    auto fb = build_fb_qs_mpz(mpN, k, B);
    if (fb.direct_factor > 1) {
        mpz_t mf, mq; mpz_init_set_ui(mf, fb.direct_factor); mpz_init(mq);
        mpz_divexact(mq, mpN, mf);
        if (mpz_cmp(mf, mq) > 0) mpz_swap(mf, mq);
        res.found = true; res.p_str = mpz_to_str(mf); res.q_str = mpz_to_str(mq);
        mpz_clear(mf); mpz_clear(mq); res.t_total = now_sec() - t0; return res;
    }

    const size_t K = fb.odd_primes.size();
    res.B = B; res.K = K; res.k = k;

    mpz_t mp_kN, mp_2kN, mp_sqrt2kN, mp_a, mp_b, mp_c, mp_tmp, mp_qinv, mp_xrel;
    mpz_init(mp_kN); mpz_init(mp_2kN); mpz_init(mp_sqrt2kN);
    mpz_init(mp_a); mpz_init(mp_b); mpz_init(mp_c); mpz_init(mp_tmp);
    mpz_init(mp_qinv); mpz_init(mp_xrel);

    mpz_mul_ui(mp_kN, mpN, k);
    mpz_mul_2exp(mp_2kN, mp_kN, 1);
    mpz_sqrt(mp_sqrt2kN, mp_2kN);

    mpz_fdiv_q_ui(mp_tmp, mp_sqrt2kN, M);
    mpz_sqrt(mp_tmp, mp_tmp);
    u64 q_target = std::max<u64>((u64)B + 2, mpz_get_ui(mp_tmp));
    u64 q_cur = next_prime_u64(q_target);

    u64 lp_bound = std::min<u64>((u64)B * B - 1, (u64)pc.lp_mult * B);
    u64 lp2_bound = pc.use_2lp ? std::min<u64>(lp_bound * lp_bound, std::min<u64>((u64)1ULL << 46, (u64)B * B * 64ULL)) : lp_bound;
    RelationStore256 store(mpN, fb.odd_primes, lp_bound, pc.use_2lp ? lp2_bound : 0, pc.use_2lp);
    size_t target_rels = K + 32;

    const u32 min_sieve_p = (bits >= 184) ? 23 : ((bits >= 144) ? 17 : 13);
    double cof_bits = pc.use_2lp ? (0.72 * std::log2((double)lp2_bound)) : (std::log2((double)lp_bound) - 1.5);
    double small_bias = (min_sieve_p >= 23) ? 10.0 : ((min_sieve_p >= 17) ? 8.5 : 7.5);
    double fudge_bits = cof_bits + small_bias;
    int est_max_bits = (bits + bit_length_u64(k)) / 2 + bit_length_u64(M) + 2;
    double log_scale = std::min({2.0, 118.0 / std::max(1.0, (double)est_max_bits - fudge_bits), 92.0 / std::max(1.0, fudge_bits)});
    int fudge_scaled = (int)std::ceil(fudge_bits * log_scale);

    std::vector<FastMod32> fmods(K);
    std::vector<u8> log_w(K);
    size_t start_p_idx = 0, bucket_p_idx = K, size_p_idx = K;
    for (size_t i = 0; i < K; ++i) {
        u32 p = fb.odd_primes[i];
        fmods[i] = FastMod32::make(p);
        log_w[i] = (u8)std::max(1, (int)std::llround(std::log2((double)p) * log_scale));
        if (p < min_sieve_p) start_p_idx = i + 1;
        if (bucket_p_idx == K && p >= 16384) bucket_p_idx = i;
        if (size_p_idx == K && p >= 2 * M) size_p_idx = i;
    }
    const size_t small_end_idx = (bucket_p_idx < K && K - bucket_p_idx < 262144) ? bucket_p_idx : K;

    std::vector<u32> soln1(K), soln2(K);
    SieveWorkspace ws;
    U256 N256 = U256::from_mpz(mpN);
    Mont256 mont(N256);

    double bit_sum = 0.0;
    while (store.fulls.size() < target_rels && res.polys < max_polys && store.direct_factor.is_zero()) {
        while (true) {
            if ((q_cur & 3) == 3) {
                u64 n_mod_q = mpz_fdiv_ui(mpN, q_cur);
                if (n_mod_q == 0 && mpz_cmp_ui(mpN, q_cur) > 0) {
                    store.direct_factor = U256::from_u64(q_cur);
                    break;
                }
                u64 kn_mod_q = mulmod_u64(n_mod_q, k % q_cur, q_cur);
                if (kn_mod_q != 0 && legendre_u64(kn_mod_q, q_cur) == 1) break;
            }
            q_cur = next_prime_u64(q_cur + 2);
        }
        if (!store.direct_factor.is_zero()) break;

        u64 q = q_cur;
        q_cur = next_prime_u64(q + 2);

        // Door C Hensel lift mod q^2 (works for all q < 2^62 via exact GMP lift!)
        u64 kn_mod_q = mpz_fdiv_ui(mp_kN, q);
        i64 r1_s = tonelli_shanks_u64(kn_mod_q, q);
        if (r1_s <= 0) continue;
        u64 r1 = (u64)r1_s;
        // diff = ((kN - r1^2) / q) mod q
        mpz_set_u128(mp_tmp, (u128)r1 * r1);
        mpz_sub(mp_tmp, mp_kN, mp_tmp);
        mpz_divexact_ui(mp_tmp, mp_tmp, q);
        u64 diff_q = mpz_fdiv_ui(mp_tmp, q);
        u64 inv2r = modinv_u64((2 * r1) % q, q);
        u64 lift_k = mulmod_u64(diff_q, inv2r, q);
        u128 q2 = (u128)q * q;
        u128 b_u = (u128)r1 + (u128)q * lift_k;
        if (b_u > (q2 >> 1)) b_u = q2 - b_u;

        mpz_set_u128(mp_a, q2);
        mpz_set_u128(mp_b, b_u);
        mpz_mul(mp_tmp, mp_b, mp_b);
        mpz_sub(mp_tmp, mp_tmp, mp_kN);
        mpz_divexact(mp_c, mp_tmp, mp_a);
        I256 c_i256 = I256::from_mpz(mp_c);

        mpz_set_ui(mp_tmp, q);
        if (!mpz_invert(mp_qinv, mp_tmp, mpN)) {
            store.check_gcd_u64(q);
            break;
        }
        U256 q_inv_m = mont.to_mont(U256::from_mpz(mp_qinv));
        ++res.polys;

        double ts0 = now_sec();
        for (size_t i = start_p_idx; i < K; ++i) {
            u32 p = fb.odd_primes[i];
            u32 a_mod = (u32)(q2 % p);
            if (a_mod == 0) { soln1[i] = UINT32_MAX; soln2[i] = UINT32_MAX; continue; }
            u32 a_inv = (u32)modinv_u64(a_mod, p);
            u32 r = fb.roots[i];
            u32 b_mod = (u32)(b_u % p);
            u32 M_mod = fmods[i].rem(M);
            if (r == 0) {
                u32 x1 = (u32)(((u64)(p - b_mod) * a_inv) % p);
                u32 s1 = x1 + M_mod; if (s1 >= p) s1 -= p;
                soln1[i] = s1; soln2[i] = UINT32_MAX;
            } else {
                u32 d1 = (r >= b_mod) ? (r - b_mod) : (r + p - b_mod);
                u32 rn = p - r;
                u32 d2 = (rn >= b_mod) ? (rn - b_mod) : (rn + p - b_mod);
                u32 x1 = (u32)(((u64)d1 * a_inv) % p);
                u32 x2 = (u32)(((u64)d2 * a_inv) % p);
                u32 s1 = x1 + M_mod; if (s1 >= p) s1 -= p;
                u32 s2 = x2 + M_mod; if (s2 >= p) s2 -= p;
                soln1[i] = s1; soln2[i] = (s2 == s1) ? UINT32_MAX : s2;
            }
        }

        double poly_avg_bits = 0.0;
        build_subblock_inits(M, U256::from_u128(q2), I256::from_u256(U256::from_u128(b_u), false), c_i256,
                             log_scale, fudge_scaled, ws.sub_init, poly_avg_bits);
        res.cands += 2 * M;
        bit_sum += (double)(2 * M) * poly_avg_bits;

        sieve_poly_bucketed(M, fb.odd_primes, log_w, soln1, soln2, start_p_idx, bucket_p_idx, size_p_idx,
                            ws.sub_init, ws);
        res.t_main += now_sec() - ts0;

        double tc0 = now_sec();
        res.survivors += ws.hits.size();
        for (size_t hi = 0; hi < ws.hits.size(); ++hi) {
            u32 pos = ws.hits[hi];
            i64 x = (i64)pos - (i64)M;
            I256 qx = eval_Q_i256(q2, (i128)b_u, c_i256, x);
            if (qx.mag.is_zero()) continue;

            u16 e2 = 0;
            u64 cof = 0;
            u32 bp_beg = ws.hit_bp_off[hi], bp_end = ws.hit_bp_off[hi + 1];
            if (!fast_trial_divide_u256(pos, qx.mag, fb.odd_primes, fmods, soln1, soln2,
                                        start_p_idx, small_end_idx,
                                        ws.hit_bp_pool.data() + bp_beg, bp_end - bp_beg,
                                        nullptr, lp2_bound, e2, ws.exps_buf, cof)) {
                continue;
            }

            u64 L1 = 1, L2 = 1;
            if (cof == 1) {
            } else if (cof <= lp_bound) {
                if (store.check_gcd_u64(cof)) break;
                if (cof >= (u64)B * B && !is_prime_u64(cof)) continue;
                L1 = cof;
            } else if (pc.use_2lp && cof <= lp2_bound) {
                if (is_prp2_u64(cof)) continue;
                u64 f = split_composite_u64(cof, 2048);
                if (f <= 1 || f >= cof) continue;
                u64 f2 = cof / f;
                if (f > lp_bound || f2 > lp_bound) continue;
                if ((f >= (u64)B * B && !is_prime_u64(f)) || (f2 >= (u64)B * B && !is_prime_u64(f2))) continue;
                if (store.check_gcd_u64(f) || store.check_gcd_u64(f2)) break;
                L1 = f; L2 = f2;
            } else continue;

            // x_rel = (a*x + b) * q^(-1) mod N
            I256 axb = I256::add(I256::from_i128_mul_i64((i128)q2, x), I256{U256::from_u128(b_u), false});
            axb.mag.to_mpz(mp_xrel);
            if (axb.neg) mpz_neg(mp_xrel, mp_xrel);
            mpz_mod(mp_xrel, mp_xrel, mpN);
            U256 x_rel = mont.from_mont(mont.mul(mont.to_mont(U256::from_mpz(mp_xrel)), q_inv_m));

            store.add_factored_relation(x_rel, qx.neg ? 1 : 0, e2, std::move(ws.exps_buf), L1, L2);
            if (store.fulls.size() >= target_rels || !store.direct_factor.is_zero()) break;
        }
        res.t_cof += now_sec() - tc0;
    }

    auto la = store.solve_gf2();
    res.found = la.found; res.p_str = la.p_str; res.q_str = la.q_str;
    res.fulls = store.fulls.size(); res.direct_fulls = store.n_direct_fulls;
    res.lp1_partials = store.n_1lp_partials; res.lp2_partials = store.n_2lp_partials;
    res.lp_combined = store.n_lp_combined;
    res.avg_cand_bits = bit_sum / (double)std::max<size_t>(1, res.cands);
    res.t_la = la.la_s;
    res.t_total = now_sec() - t0;

    mpz_clear(mp_kN); mpz_clear(mp_2kN); mpz_clear(mp_sqrt2kN);
    mpz_clear(mp_a); mpz_clear(mp_b); mpz_clear(mp_c); mpz_clear(mp_tmp);
    mpz_clear(mp_qinv); mpz_clear(mp_xrel);
    return res;
}

// =============================================================================
// 8. Engine 2D (FLAGSHIP): Multi-Limb 512-bit Deterministic SIQS
//    (16KB Bucket Sieve + 4KB Parabolic Sub-Block Thresholds + SIMD Gray-Code
//     + 2LP + Sparse Block Lanczos + Persistent <=4T Worker Pool!)
// =============================================================================

struct AcceptedCandidate512 {
    U512 x_rel;
    u8 sgn;
    u16 e2;
    std::vector<std::pair<u32, u16>> exps;
    u64 L1, L2;
};

SubexpResult factor_siqs_native(
    const mpz_t mpN,
    u32 B_override = 0,
    u32 M_override = 0,
    size_t max_a = 200000,
    int lp2_override = 0,
    int n_threads = 1
) {
    double t0 = now_sec();
    SubexpResult res;
    n_threads = std::clamp(n_threads, 1, 4);
    res.threads = n_threads;
    res.method = (n_threads > 1) ? ("SIQS(" + std::to_string(n_threads) + "T)") : "SIQS(GrayCode)+Sieve";

    int bits = (int)mpz_sizeinbase(mpN, 2);
    auto [k, dir] = choose_ks_mpz(mpN, false);
    if (!dir.empty()) {
        mpz_t mf, mq; mpz_init_set_str(mf, dir.c_str(), 10); mpz_init(mq);
        mpz_divexact(mq, mpN, mf);
        if (mpz_cmp(mf, mq) > 0) mpz_swap(mf, mq);
        res.found = true; res.p_str = mpz_to_str(mf); res.q_str = mpz_to_str(mq);
        mpz_clear(mf); mpz_clear(mq); res.t_total = now_sec() - t0; return res;
    }

    auto pc = choose_params(bits, "siqs", lp2_override);
    res.used_2lp = pc.use_2lp;
    u32 B = B_override ? B_override : pc.B;
    u32 M = M_override ? M_override : pc.sieve_M;

    auto fb = build_fb_qs_mpz(mpN, k, B);
    if (fb.direct_factor > 1) {
        mpz_t mf, mq; mpz_init_set_ui(mf, fb.direct_factor); mpz_init(mq);
        mpz_divexact(mq, mpN, mf);
        if (mpz_cmp(mf, mq) > 0) mpz_swap(mf, mq);
        res.found = true; res.p_str = mpz_to_str(mf); res.q_str = mpz_to_str(mq);
        mpz_clear(mf); mpz_clear(mq); res.t_total = now_sec() - t0; return res;
    }

    const size_t K = fb.odd_primes.size();
    res.B = B; res.K = K; res.k = k;

    mpz_t mp_kN, mp_2kN, mp_sqrt2kN, mp_tmp;
    mpz_init(mp_kN); mpz_init(mp_2kN); mpz_init(mp_sqrt2kN); mpz_init(mp_tmp);
    mpz_mul_ui(mp_kN, mpN, k);
    mpz_mul_2exp(mp_2kN, mp_kN, 1);
    mpz_sqrt(mp_sqrt2kN, mp_2kN);

    mpz_fdiv_q_ui(mp_tmp, mp_sqrt2kN, M);
    if (mpz_cmp_ui(mp_tmp, 1000) < 0) mpz_set_ui(mp_tmp, 1000);
    double log_at = mpz_log_d(mp_tmp);
    double log2_at = log_at / std::log(2.0);

    // Choose s so each prime q_j ~ 2000..6000 (s in [3, 12], amortizing Gray-code setup up to 350b+!)
    int s = (int)std::llround(log2_at / 11.6);
    s = std::clamp(s, 3, 12);
    double log_q_ideal = log_at / (double)s;
    double q_ideal = std::exp(log_q_ideal);
    while (q_ideal > 0.70 * (double)B && s < 13) {
        ++s;
        log_q_ideal = log_at / (double)s;
        q_ideal = std::exp(log_q_ideal);
    }

    std::vector<u32> cand_idxs;
    std::vector<u32> zero_root_idxs;
    for (size_t i = 0; i < K; ++i) {
        if (fb.roots[i] == 0) zero_root_idxs.push_back((u32)i);
        else if (fb.odd_primes[i] >= 29) cand_idxs.push_back((u32)i);
    }
    size_t center = 0;
    while (center + 1 < cand_idxs.size() && (double)fb.odd_primes[cand_idxs[center]] < q_ideal) ++center;
    size_t pool_half = 48;
    size_t pool_lo = (center > pool_half) ? (center - pool_half) : 0;
    size_t pool_hi = std::min(cand_idxs.size(), pool_lo + 2 * pool_half);
    if (pool_hi - pool_lo < (size_t)s + 6) { pool_lo = 0; pool_hi = cand_idxs.size(); }
    std::vector<u32> ordered_pool(cand_idxs.begin() + (ptrdiff_t)pool_lo, cand_idxs.begin() + (ptrdiff_t)pool_hi);
    if ((int)ordered_pool.size() < s) s = std::max(2, (int)ordered_pool.size());
    std::sort(ordered_pool.begin(), ordered_pool.end(), [&](u32 a_i, u32 b_i) {
        double da = std::fabs(std::log((double)fb.odd_primes[a_i]) - log_q_ideal);
        double db = std::fabs(std::log((double)fb.odd_primes[b_i]) - log_q_ideal);
        return (da != db) ? (da < db) : (a_i < b_i);
    });
    const size_t P_sz = ordered_pool.size();

    struct AHeapItem {
        double score;
        std::vector<u32> pos;
        bool operator>(const AHeapItem& o) const {
            return (score != o.score) ? (score > o.score) : (pos > o.pos);
        }
    };
    std::priority_queue<AHeapItem, std::vector<AHeapItem>, std::greater<AHeapItem>> a_pq;
    std::set<std::vector<u32>> seen_a;
    auto score_tuple = [&](const std::vector<u32>& pos) -> double {
        double lp = 0.0;
        for (u32 idx : pos) lp += std::log((double)fb.odd_primes[ordered_pool[idx]]);
        return std::fabs(lp - log_at);
    };
    {
        std::vector<u32> init(s);
        for (int i = 0; i < s; ++i) init[i] = (u32)i;
        a_pq.push({score_tuple(init), init});
        seen_a.insert(init);
    }

    auto pop_next_a = [&](std::vector<u32>& a_fb_idxs_out, U256& a_val_out) -> bool {
        while (!a_pq.empty()) {
            auto top = a_pq.top(); a_pq.pop();
            auto pos_tup = std::move(top.pos);
            for (int j = 0; j < s; ++j) {
                u32 nxt = pos_tup[j] + 1;
                if ((size_t)nxt < P_sz && (j == s - 1 || nxt < pos_tup[j + 1])) {
                    auto nt = pos_tup; nt[j] = nxt;
                    if (seen_a.insert(nt).second) a_pq.push({score_tuple(nt), std::move(nt)});
                }
            }
            a_fb_idxs_out.resize(s);
            U256 a_val = U256::from_u64(1);
            bool ovf = false;
            for (int j = 0; j < s; ++j) {
                u32 fidx = ordered_pool[pos_tup[j]];
                a_fb_idxs_out[j] = fidx;
                u32 qj = fb.odd_primes[fidx];
                if (a_val.bit_length() + bit_length_u64(qj) > 210) { ovf = true; break; }
                a_val = U256::mul_u64(a_val, qj);
            }
            if (!ovf) {
                std::sort(a_fb_idxs_out.begin(), a_fb_idxs_out.end());
                a_val_out = a_val;
                return true;
            }
        }
        return false;
    };

    u64 lp_bound = std::min<u64>((u64)B * B - 1, (u64)pc.lp_mult * B);
    u64 lp2_bound = pc.use_2lp
        ? std::min<u64>(lp_bound * lp_bound, std::min<u64>(1ULL << 52, (u64)B * B * 512ULL))
        : lp_bound;
    RelationStore512 store(mpN, fb.odd_primes, lp_bound, pc.use_2lp ? lp2_bound : 0, pc.use_2lp);
    const U512 N512 = store.N;
    size_t target_rels = K + 48;

    const u32 min_sieve_p = (bits >= 224) ? 31 : ((bits >= 184) ? 29 : ((bits >= 144) ? 19 : 13));
    double cof_bits = pc.use_2lp ? (0.80 * std::log2((double)lp2_bound)) : (std::log2((double)lp_bound) - 1.5);
    double small_bias = (min_sieve_p >= 31) ? 11.2 : ((min_sieve_p >= 29) ? 10.5 : ((min_sieve_p >= 19) ? 9.0 : 7.5));
    double fudge_bits = cof_bits + small_bias;
    int est_max_bits = (bits + bit_length_u64(k)) / 2 + bit_length_u64(M) + 2;
    double log_scale = std::min({2.0, 118.0 / std::max(1.0, (double)est_max_bits - fudge_bits), 92.0 / std::max(1.0, fudge_bits)});
    int fudge_scaled = (int)std::ceil(fudge_bits * log_scale);

    std::vector<FastMod32> fmods(K);
    std::vector<u8> log_w(K);
    size_t start_p_idx = 0, bucket_p_idx = K, size_p_idx = K;
    for (size_t i = 0; i < K; ++i) {
        u32 p = fb.odd_primes[i];
        fmods[i] = FastMod32::make(p);
        log_w[i] = (u8)std::max(1, (int)std::llround(std::log2((double)p) * log_scale));
        if (p < min_sieve_p) start_p_idx = i + 1;
        if (bucket_p_idx == K && p >= 16384) bucket_p_idx = i;
        if (size_p_idx == K && p >= 2 * M) size_p_idx = i;
    }
    const size_t small_end_idx = (bucket_p_idx < K && K - bucket_p_idx < 262144) ? bucket_p_idx : K;
    const u32 n_gray = 1U << (s - 1);

    struct AJob {
        std::vector<u32> a_fb_idxs;
        U256 a_val{};
    };
    struct WorkerStats {
        size_t polys = 0, cands = 0, survivors = 0;
        double bit_sum = 0.0, t_sieve = 0.0, t_cof = 0.0;
        std::vector<AcceptedCandidate512> accepted;
        void reset() {
            polys = cands = survivors = 0;
            bit_sum = t_sieve = t_cof = 0.0;
            accepted.clear();
        }
    };
    struct WorkerCtx {
        std::vector<u32> soln1, soln2;
        std::vector<std::vector<u32>> Bainv2;
        std::vector<u8> is_a_prime;
        SieveWorkspace ws;
        mpz_t w_a, w_b, w_c, w_tmp, w_xrel;
        WorkerCtx(size_t K_, int s_)
            : soln1(K_), soln2(K_), Bainv2((size_t)std::max(1, s_ - 1), std::vector<u32>(K_, 0)), is_a_prime(K_, 0) {
            mpz_init(w_a); mpz_init(w_b); mpz_init(w_c); mpz_init(w_tmp); mpz_init(w_xrel);
        }
        ~WorkerCtx() {
            mpz_clear(w_a); mpz_clear(w_b); mpz_clear(w_c); mpz_clear(w_tmp); mpz_clear(w_xrel);
        }
        WorkerCtx(const WorkerCtx&) = delete;
        WorkerCtx& operator=(const WorkerCtx&) = delete;
    };

    auto process_a_job = [&](const AJob& job, WorkerStats& st, WorkerCtx& wc, bool early_stop_single) {
        const U256& a_val = job.a_val;
        const auto& a_fb_idxs = job.a_fb_idxs;
        const bool a_fits128 = a_val.fits_u128();
        const u128 a128 = a_val.lo128();
        for (u32 fidx : a_fb_idxs) wc.is_a_prime[fidx] = 1;

        std::vector<U256> B_basis(s);
        std::vector<U256> twoB_basis(s);
        I256 b_cur{};
        for (int j = 0; j < s; ++j) {
            u32 fidx = a_fb_idxs[j];
            u32 qj = fb.odd_primes[fidx];
            u32 t_j = fb.roots[fidx];
            U256 a_div = a_val;
            a_div.div_u32_inplace(qj);
            u64 inv_q = modinv_u64(a_div.rem_u32(qj), qj);
            u64 gamma = mulmod_u64(t_j, inv_q, qj);
            if (gamma > (qj >> 1)) gamma = qj - gamma;
            U256 Bj = U256::mul_u64(a_div, gamma);
            B_basis[j] = Bj;
            twoB_basis[j] = Bj;
            twoB_basis[j].shl1_inplace();
            b_cur = I256::add(b_cur, I256::from_u256(Bj, false));
        }

        double ts_init0 = now_sec();
        const u32* __restrict pr = fb.odd_primes.data();
        const u32* __restrict rts = fb.roots.data();
        const bool b_fits128 = b_cur.mag.fits_u128();
        const i128 b128 = b_fits128 ? (b_cur.neg ? -(i128)b_cur.mag.lo128() : (i128)b_cur.mag.lo128()) : 0;

        for (size_t i = start_p_idx; i < K; ++i) {
            if (wc.is_a_prime[i]) { wc.soln1[i] = UINT32_MAX; wc.soln2[i] = UINT32_MAX; continue; }
            u32 p = pr[i];
            u32 a_mod = a_fits128 ? (u32)(a128 % p) : a_val.rem_u32(p);
            if (a_mod == 0) { wc.soln1[i] = UINT32_MAX; wc.soln2[i] = UINT32_MAX; continue; }
            u32 a_inv = (u32)modinv_u64(a_mod, p);
            u32 r = rts[i];
            u32 b_mod = b_fits128 ? (u32)mod_i128_u64(b128, p) : b_cur.rem_u32(p);
            u32 M_mod = fmods[i].rem(M);
            if (r == 0) {
                u32 x1 = (u32)(((u64)(p - b_mod) * a_inv) % p);
                u32 s1 = x1 + M_mod; if (s1 >= p) s1 -= p;
                wc.soln1[i] = s1; wc.soln2[i] = UINT32_MAX;
            } else {
                u32 d1 = (r >= b_mod) ? (r - b_mod) : (r + p - b_mod);
                u32 rn = p - r;
                u32 d2 = (rn >= b_mod) ? (rn - b_mod) : (rn + p - b_mod);
                u32 x1 = (u32)(((u64)d1 * a_inv) % p);
                u32 x2 = (u32)(((u64)d2 * a_inv) % p);
                u32 s1 = x1 + M_mod; if (s1 >= p) s1 -= p;
                u32 s2 = x2 + M_mod; if (s2 >= p) s2 -= p;
                wc.soln1[i] = s1; wc.soln2[i] = (s2 == s1) ? UINT32_MAX : s2;
            }
            for (int v = 0; v < s - 1; ++v) {
                u32 twoB_mod = twoB_basis[v].fits_u128()
                    ? (u32)(twoB_basis[v].lo128() % p)
                    : twoB_basis[v].rem_u32(p);
                wc.Bainv2[v][i] = (u32)(((u64)twoB_mod * a_inv) % p);
            }
        }
        st.t_sieve += now_sec() - ts_init0;

        std::vector<std::pair<u32, u16>> extra_a_exps(s);
        for (int j = 0; j < s; ++j) extra_a_exps[j] = {a_fb_idxs[j], 1};
        a_val.to_mpz(wc.w_a);

        for (u32 gi = 0; gi < n_gray; ++gi) {
            if (early_stop_single && (store.fulls.size() >= target_rels || !store.direct_factor.is_zero())) break;

            if (gi > 0) {
                double tg0 = now_sec();
                int v = __builtin_ctz(gi);
                u32 gray = gi ^ (gi >> 1);
                bool sub_b = ((gray >> v) & 1U) != 0;
                const u32* __restrict delta = wc.Bainv2[v].data();
                u32* __restrict s1p = wc.soln1.data();
                u32* __restrict s2p = wc.soln2.data();
                if (sub_b) {
                    b_cur = I256::sub(b_cur, I256::from_u256(twoB_basis[v], false));
                    for (size_t i = start_p_idx; i < K; ++i) {
                        u32 p = pr[i], d = delta[i];
                        u32 a1 = s1p[i] + d; s1p[i] = (a1 >= p) ? (a1 - p) : a1;
                        u32 a2 = s2p[i] + d; s2p[i] = (a2 >= p) ? (a2 - p) : a2;
                    }
                } else {
                    b_cur = I256::add(b_cur, I256::from_u256(twoB_basis[v], false));
                    for (size_t i = start_p_idx; i < K; ++i) {
                        u32 p = pr[i], d = delta[i];
                        u32 a1 = s1p[i]; s1p[i] = (a1 >= d) ? (a1 - d) : (a1 + p - d);
                        u32 a2 = s2p[i]; s2p[i] = (a2 >= d) ? (a2 - d) : (a2 + p - d);
                    }
                }
                for (u32 idx : a_fb_idxs) {
                    if (idx >= start_p_idx) { s1p[idx] = UINT32_MAX; s2p[idx] = UINT32_MAX; }
                }
                for (u32 idx : zero_root_idxs) {
                    if (idx >= start_p_idx) s2p[idx] = UINT32_MAX;
                }
                st.t_sieve += now_sec() - tg0;
            }

            b_cur.to_mpz(wc.w_b);
            mpz_mul(wc.w_tmp, wc.w_b, wc.w_b);
            mpz_sub(wc.w_tmp, wc.w_tmp, mp_kN);
            mpz_divexact(wc.w_c, wc.w_tmp, wc.w_a);
            I256 c_i256 = I256::from_mpz(wc.w_c);
            ++st.polys;

            double poly_avg_bits = 0.0;
            build_subblock_inits(M, a_val, b_cur, c_i256, log_scale, fudge_scaled, wc.ws.sub_init, poly_avg_bits);
            st.cands += 2 * M;
            st.bit_sum += (double)(2 * M) * poly_avg_bits;

            double ts0 = now_sec();
            sieve_poly_bucketed(M, fb.odd_primes, log_w, wc.soln1, wc.soln2, start_p_idx, bucket_p_idx, size_p_idx,
                                wc.ws.sub_init, wc.ws);
            st.t_sieve += now_sec() - ts0;

            double tc0 = now_sec();
            st.survivors += wc.ws.hits.size();
            for (size_t hi = 0; hi < wc.ws.hits.size(); ++hi) {
                u32 pos = wc.ws.hits[hi];
                i64 x = (i64)pos - (i64)M;
                I256 qx = eval_Q_i256(a_val, b_cur, c_i256, x);
                if (qx.mag.is_zero()) continue;

                u16 e2 = 0;
                u64 cof = 0;
                u32 bp_beg = wc.ws.hit_bp_off[hi], bp_end = wc.ws.hit_bp_off[hi + 1];
                if (!fast_trial_divide_u256(pos, qx.mag, fb.odd_primes, fmods, wc.soln1, wc.soln2,
                                            start_p_idx, small_end_idx,
                                            wc.ws.hit_bp_pool.data() + bp_beg, bp_end - bp_beg,
                                            &a_fb_idxs, lp2_bound, e2, wc.ws.exps_buf, cof)) {
                    continue;
                }

                u64 L1 = 1, L2 = 1;
                if (cof == 1) {
                } else if (cof <= lp_bound) {
                    if (cof >= (u64)B * B && !is_prime_u64(cof)) continue;
                    L1 = cof;
                } else if (pc.use_2lp && cof <= lp2_bound) {
                    if (is_prp2_u64(cof)) continue;
                    u64 f = split_composite_u64(cof, (cof > (1ULL << 44)) ? 1024 : 2048);
                    if (f <= 1 || f >= cof) continue;
                    u64 f2 = cof / f;
                    if (f > lp_bound || f2 > lp_bound) continue;
                    if ((f >= (u64)B * B && !is_prime_u64(f)) || (f2 >= (u64)B * B && !is_prime_u64(f2))) continue;
                    L1 = f; L2 = f2;
                } else continue;

                // Relation: (a*x + b_cur)^2 === a * Q(x) (mod N), zero-GMP fast path when |ax+b| < N!
                I256 axb = I256::add(I256::from_u256_mul_i64(a_val, x), b_cur);
                U512 axb_u = U512::from_uint(axb.mag);
                U512 x_rel;
                if (axb_u < N512) {
                    x_rel = (!axb.neg || axb_u.is_zero()) ? axb_u : U512::sub_raw(N512, axb_u);
                } else {
                    axb.to_mpz(wc.w_xrel);
                    mpz_mod(wc.w_xrel, wc.w_xrel, mpN);
                    x_rel = U512::from_mpz(wc.w_xrel);
                }

                add_sparse_exps_u32(wc.ws.exps_buf, extra_a_exps);

                if (early_stop_single) {
                    if (L1 > 1 && store.check_gcd_u64(L1)) break;
                    if (L2 > 1 && store.check_gcd_u64(L2)) break;
                    store.add_factored_relation(x_rel, qx.neg ? 1 : 0, e2, std::move(wc.ws.exps_buf), L1, L2);
                    if (store.fulls.size() >= target_rels || !store.direct_factor.is_zero()) break;
                } else {
                    st.accepted.push_back({x_rel, (u8)(qx.neg ? 1 : 0), e2, std::move(wc.ws.exps_buf), L1, L2});
                }
            }
            st.t_cof += now_sec() - tc0;
        }

        for (u32 fidx : a_fb_idxs) wc.is_a_prime[fidx] = 0;
    };

    double bit_sum = 0.0;
    size_t a_used = 0;

    if (n_threads == 1) {
        WorkerCtx wc(K, s);
        WorkerStats st;
        AJob job;
        while (store.fulls.size() < target_rels && a_used < max_a && store.direct_factor.is_zero()) {
            if (!pop_next_a(job.a_fb_idxs, job.a_val)) break;
            ++a_used;
            process_a_job(job, st, wc, true);
        }
        res.polys = st.polys; res.cands = st.cands; res.survivors = st.survivors;
        bit_sum = st.bit_sum; res.t_main = st.t_sieve; res.t_cof = st.t_cof;
    } else {
        // Persistent deterministic wave-parallel worker pool (capped <= 4 threads, zero per-wave realloc!)
        std::vector<AJob> wave((size_t)n_threads);
        std::vector<WorkerStats> wstats((size_t)n_threads);
        size_t wave_len = 0;
        std::atomic<u64> wave_epoch{0};
        std::atomic<int> wave_done{0};
        bool pool_stop = false;

        std::vector<std::thread> pool;
        pool.reserve((size_t)(n_threads - 1));
        for (int t = 1; t < n_threads; ++t) {
            pool.emplace_back([&, t]() {
                WorkerCtx wc(K, s);
                u64 my_ep = 0;
                while (true) {
                    int spins = 0;
                    while (wave_epoch.load(std::memory_order_acquire) == my_ep) {
                        if (++spins > 512) std::this_thread::yield();
                    }
                    my_ep = wave_epoch.load(std::memory_order_acquire);
                    if (pool_stop) break;
                    if ((size_t)t < wave_len) {
                        wstats[t].reset();
                        process_a_job(wave[t], wstats[t], wc, false);
                    }
                    wave_done.fetch_add(1, std::memory_order_release);
                }
            });
        }

        WorkerCtx main_wc(K, s);
        while (store.fulls.size() < target_rels && a_used < max_a && store.direct_factor.is_zero()) {
            wave_len = 0;
            for (int t = 0; t < n_threads && a_used < max_a; ++t) {
                if (!pop_next_a(wave[wave_len].a_fb_idxs, wave[wave_len].a_val)) break;
                ++a_used;
                ++wave_len;
            }
            if (wave_len == 0) break;

            double tw0 = now_sec();
            wave_done.store(0, std::memory_order_relaxed);
            wave_epoch.fetch_add(1, std::memory_order_release);
            wstats[0].reset();
            process_a_job(wave[0], wstats[0], main_wc, false);
            while (wave_done.load(std::memory_order_acquire) < n_threads - 1) {
                std::this_thread::yield();
            }
            double tw_wall = now_sec() - tw0;

            double sum_sieve = 0.0, sum_cof = 0.0;
            for (size_t t = 0; t < wave_len; ++t) {
                res.polys += wstats[t].polys;
                res.cands += wstats[t].cands;
                res.survivors += wstats[t].survivors;
                bit_sum += wstats[t].bit_sum;
                sum_sieve += wstats[t].t_sieve;
                sum_cof += wstats[t].t_cof;
                for (auto& cand : wstats[t].accepted) {
                    if (store.fulls.size() >= target_rels || !store.direct_factor.is_zero()) break;
                    if (cand.L1 > 1 && store.check_gcd_u64(cand.L1)) break;
                    if (cand.L2 > 1 && store.check_gcd_u64(cand.L2)) break;
                    store.add_factored_relation(cand.x_rel, cand.sgn, cand.e2, std::move(cand.exps), cand.L1, cand.L2);
                }
            }
            double denom = std::max(1e-9, sum_sieve + sum_cof);
            res.t_main += tw_wall * (sum_sieve / denom);
            res.t_cof += tw_wall * (sum_cof / denom);
        }

        pool_stop = true;
        wave_epoch.fetch_add(1, std::memory_order_release);
        for (auto& th : pool) th.join();
    }

    auto la = store.solve_gf2(n_threads);
    res.found = la.found; res.p_str = la.p_str; res.q_str = la.q_str;
    res.fulls = store.fulls.size(); res.direct_fulls = store.n_direct_fulls;
    res.lp1_partials = store.n_1lp_partials; res.lp2_partials = store.n_2lp_partials;
    res.lp_combined = store.n_lp_combined;
    res.avg_cand_bits = bit_sum / (double)std::max<size_t>(1, res.cands);
    res.t_la = la.la_s;
    res.used_bl = la.used_block_lanczos;
    res.sge_rows = la.sge_rows;
    res.sge_cols = la.sge_cols;
    res.bl_iters = la.bl_iters;
    res.t_total = now_sec() - t0;

    mpz_clear(mp_kN); mpz_clear(mp_2kN); mpz_clear(mp_sqrt2kN); mpz_clear(mp_tmp);
    return res;
}

bool verify_factor_str(const mpz_t mpN, const mpz_t p_exp, const mpz_t q_exp, const SubexpResult& r) {
    if (!r.found) return false;
    mpz_t gp, gq, prod;
    mpz_init_set_str(gp, r.p_str.c_str(), 10);
    mpz_init_set_str(gq, r.q_str.c_str(), 10);
    mpz_init(prod);
    mpz_mul(prod, gp, gq);
    bool ok = (mpz_cmp_ui(gp, 1) > 0 && mpz_cmp_ui(gq, 1) > 0 && mpz_cmp(prod, mpN) == 0);
    if (p_exp && q_exp) {
        ok = ok && (mpz_cmp(gp, p_exp) == 0 && mpz_cmp(gq, q_exp) == 0);
    }
    mpz_clear(gp); mpz_clear(gq); mpz_clear(prod);
    return ok;
}

void print_json_row(const mpz_t mpN, const mpz_t p_exp, const mpz_t q_exp, int bits, int seed, bool safe, const SubexpResult& r) {
    bool ok = verify_factor_str(mpN, p_exp, q_exp, r);
    std::printf(
        "{\"bits\":%d,\"seed\":%d,\"safe\":%s,\"N\":\"%s\",\"p\":\"%s\",\"q\":\"%s\","
        "\"method\":\"%s\",\"ok\":%s,\"threads\":%d,\"use_2lp\":%s,"
        "\"la_method\":\"%s\",\"sge_cols\":%zu,\"sge_rows\":%zu,\"bl_iters\":%zu,"
        "\"B\":%u,\"K\":%zu,\"k\":%llu,\"polys\":%zu,\"cands\":%zu,\"survivors\":%zu,"
        "\"avg_bits\":%.2f,\"fulls\":%zu,\"direct_fulls\":%zu,\"lp1\":%zu,\"lp2\":%zu,"
        "\"lp_comb\":%zu,\"mitm_s\":%d,\"t_main_ms\":%.3f,\"t_cof_ms\":%.3f,"
        "\"t_la_ms\":%.3f,\"t_total_ms\":%.3f,\"peak_rss_mb\":%.2f}\n",
        bits, seed, safe ? "true" : "false",
        mpz_to_str(mpN).c_str(), r.p_str.c_str(), r.q_str.c_str(),
        r.method.c_str(), ok ? "true" : "false", r.threads, r.used_2lp ? "true" : "false",
        r.used_bl ? "block_lanczos" : "dense_sge", r.sge_cols, r.sge_rows, r.bl_iters,
        r.B, r.K, (unsigned long long)r.k, r.polys, r.cands, r.survivors,
        r.avg_cand_bits, r.fulls, r.direct_fulls, r.lp1_partials, r.lp2_partials,
        r.lp_combined, r.mitm_s,
        r.t_main * 1e3, r.t_cof * 1e3, r.t_la * 1e3, r.t_total * 1e3, peak_rss_mb()
    );
    std::fflush(stdout);
}

} // namespace

int main(int argc, char** argv) {
    std::string mode = "all";
    std::string single_N;
    int bench_min = 64, bench_max = 128, bench_step = 8, seeds = 3;
    bool safe_primes = true;
    bool json_out = false;
    int lp2_override = 0; // 0=auto, -1=1LP only, +1=2LP on
    int threads = 1;
    u32 B_override = 0, M_override = 0;
    int mitm_max_bits = 128;

    for (int i = 1; i < argc; ++i) {
        std::string arg = argv[i];
        if (arg == "--mode" && i + 1 < argc) mode = argv[++i];
        else if (arg == "--single" && i + 1 < argc) single_N = argv[++i];
        else if (arg == "--min-bits" && i + 1 < argc) bench_min = std::atoi(argv[++i]);
        else if (arg == "--max-bits" && i + 1 < argc) bench_max = std::atoi(argv[++i]);
        else if (arg == "--step" && i + 1 < argc) bench_step = std::atoi(argv[++i]);
        else if (arg == "--seeds" && i + 1 < argc) seeds = std::atoi(argv[++i]);
        else if (arg == "--mitm-max-bits" && i + 1 < argc) mitm_max_bits = std::atoi(argv[++i]);
        else if (arg == "--threads" && i + 1 < argc) threads = std::atoi(argv[++i]);
        else if (arg == "--B" && i + 1 < argc) B_override = (u32)std::atoi(argv[++i]);
        else if (arg == "--M" && i + 1 < argc) M_override = (u32)std::atoi(argv[++i]);
        else if (arg == "--regular") safe_primes = false;
        else if (arg == "--safe") safe_primes = true;
        else if (arg == "--no-2lp") lp2_override = -1;
        else if (arg == "--with-2lp") lp2_override = +1;
        else if (arg == "--json") json_out = true;
    }

    auto run_one = [&](const mpz_t mpN, const std::string& m) -> SubexpResult {
        if (m == "cl_mitm") return factor_cl_mitm_bernstein(mpN, B_override, 4, 8000000, lp2_override);
        if (m == "mitm" || m == "qs_mitm") return factor_qs_mitm_bernstein(mpN, B_override, 4, 8000000, lp2_override);
        if (m == "mpqs") return factor_mpqs_native(mpN, B_override, M_override, 60000, lp2_override);
        return factor_siqs_native(mpN, B_override, M_override, 80000, lp2_override, threads);
    };

    if (!single_N.empty()) {
        mpz_t mpN; mpz_init_set_str(mpN, single_N.c_str(), 10);
        std::string m = (mode == "all") ? "siqs" : mode;
        auto r = run_one(mpN, m);
        bool ok = verify_factor_str(mpN, nullptr, nullptr, r);
        int nb = (int)mpz_sizeinbase(mpN, 2);
        if (json_out) {
            std::printf(
                "{\"bits\":%d,\"N\":\"%s\",\"method\":\"%s\",\"ok\":%s,\"threads\":%d,\"use_2lp\":%s,"
                "\"p\":\"%s\",\"q\":\"%s\",\"B\":%u,\"K\":%zu,\"polys\":%zu,\"cands\":%zu,"
                "\"fulls\":%zu,\"lp_comb\":%zu,\"t_main_ms\":%.3f,\"t_cof_ms\":%.3f,"
                "\"t_la_ms\":%.3f,\"t_total_ms\":%.3f}\n",
                nb, mpz_to_str(mpN).c_str(), r.method.c_str(), ok ? "true" : "false",
                r.threads, r.used_2lp ? "true" : "false", r.p_str.c_str(), r.q_str.c_str(),
                r.B, r.K, r.polys, r.cands, r.fulls, r.lp_combined,
                r.t_main * 1e3, r.t_cof * 1e3, r.t_la * 1e3, r.t_total * 1e3
            );
        } else {
            std::printf("N (%db) = %s * %s | %s 2lp=%d B=%u K=%zu polys=%zu cands=%zu full=%zu(lp=%zu) | "
                        "main=%.2fms cof=%.2fms la=%.2fms TOTAL=%.2fms [%s]\n",
                        nb, r.p_str.c_str(), r.q_str.c_str(), r.method.c_str(), (int)r.used_2lp,
                        r.B, r.K, r.polys, r.cands, r.fulls, r.lp_combined,
                        r.t_main * 1e3, r.t_cof * 1e3, r.t_la * 1e3, r.t_total * 1e3,
                        ok ? "OK" : "FAIL");
        }
        mpz_clear(mpN);
        return ok ? 0 : 1;
    }

    std::vector<std::string> modes;
    if (mode == "all") modes = {"cl_mitm", "mitm", "mpqs", "siqs"};
    else modes = {mode};

    if (!json_out) {
        std::printf("%4s | %4s | %23s | %3s | %6s | %5s | %6s | %10s | %6s | %11s | %8s | %8s | %7s | %9s | %s\n",
                    "bits", "seed", "method", "2lp", "B", "K", "polys", "cands", "avgB",
                    "full(lpC)", "main_ms", "cof_ms", "la_ms", "total_ms", "st");
    }

    int failures = 0;
    mpz_t mp_p, mp_q, mp_N;
    mpz_init(mp_p); mpz_init(mp_q); mpz_init(mp_N);

    for (int bits = bench_min; bits <= bench_max; bits += bench_step) {
        for (int s = 0; s < seeds; ++s) {
            make_semiprime_mpz(mp_p, mp_q, mp_N, bits, s, safe_primes);
            int actual_bits = (int)mpz_sizeinbase(mp_N, 2);
            for (const auto& m : modes) {
                if (mode == "all" && (m == "mitm" || m == "cl_mitm") && bits > mitm_max_bits) continue;
                auto r = run_one(mp_N, m);
                bool ok = verify_factor_str(mp_N, mp_p, mp_q, r);
                if (!ok) ++failures;
                if (json_out) {
                    print_json_row(mp_N, mp_p, mp_q, actual_bits, s, safe_primes, r);
                } else {
                    std::printf("%4d | %4d | %23s | %3d | %6u | %5zu | %6zu | %10zu | %6.1f | %5zu(%4zu) | %8.2f | %8.2f | %7.2f | %9.2f | %s\n",
                                actual_bits, s, r.method.c_str(), (int)r.used_2lp,
                                r.B, r.K, r.polys, r.cands, r.avg_cand_bits,
                                r.fulls, r.lp_combined, r.t_main * 1e3, r.t_cof * 1e3,
                                r.t_la * 1e3, r.t_total * 1e3, ok ? "OK" : "FAIL");
                    std::fflush(stdout);
                }
            }
        }
    }

    mpz_clear(mp_p); mpz_clear(mp_q); mpz_clear(mp_N);
    return failures == 0 ? 0 : 1;
}
