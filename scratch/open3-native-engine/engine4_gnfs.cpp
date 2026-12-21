#include "common/block_lanczos.hpp"
#include "common/factor_common.hpp"
#include "common/gnfs_core.hpp"
#include "common/mont128.hpp"
#include "common/u256_mont.hpp"

#include <gmp.h>
#include <sys/resource.h>

#include <algorithm>
#include <atomic>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <string>
#include <thread>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>

using namespace open3;
using namespace open3::gnfs;

namespace {

inline double peak_rss_mb() {
    struct rusage ru{};
    getrusage(RUSAGE_SELF, &ru);
#ifdef __APPLE__
    return (double)ru.ru_maxrss / (1024.0 * 1024.0);
#else
    return (double)ru.ru_maxrss / 1024.0;
#endif
}

struct FastMod32 {
    u32 p;
    u64 m;
    static FastMod32 make(u32 d) { return {d, (~0ULL / d) + 1}; }
    inline u32 rem(u32 n) const { return (u32)(((u128)(m * n) * p) >> 64); }
};

struct AFBIdeal {
    u32 p;
    u32 r;       // root in [0, p-1], or p if projective (p | a_d)
    bool is_proj;
};

struct QCharIdeal {
    u64 q;
    u64 s;
};

// =============================================================================
// 1. Parameter Schedule (128b -> 320b+)
// =============================================================================

struct GNFSParams {
    int degree = 3;
    u32 B_R = 4000;
    u32 B_A = 6000;
    u64 LP_R = 250000;
    u64 LP_A = 400000;
    u32 I = 8192;   // sieve width W = 2*I
    u32 J = 256;    // sieve height [1..J]
    u32 n_qchars = 64;
};

GNFSParams choose_gnfs_params(int bits, int deg_override = 0) {
    GNFSParams gp{};
    if (deg_override >= 3 && deg_override <= 5) gp.degree = deg_override;
    else if (bits < 248) gp.degree = 3;
    else if (bits < 340) gp.degree = 4;
    else gp.degree = 5;

    double lnN = (double)bits * std::log(2.0);
    double u = std::cbrt(lnN) * std::pow(std::log(lnN), 2.0 / 3.0);
    double L_third = std::exp(0.68 * u);

    if (bits <= 136) {
        gp.B_R = 3000;   gp.B_A = 5000;
        gp.LP_R = 250000; gp.LP_A = 400000;
        gp.I = 8192;     gp.J = 256;
    } else if (bits <= 152) {
        gp.B_R = 5500;   gp.B_A = 9500;
        gp.LP_R = 500000; gp.LP_A = 900000;
        gp.I = 8192;     gp.J = 384;
    } else if (bits <= 168) {
        gp.B_R = 10000;  gp.B_A = 16500;
        gp.LP_R = 1000000; gp.LP_A = 1800000;
        gp.I = 16384;    gp.J = 512;
    } else if (bits <= 200) {
        gp.B_R = 26000;  gp.B_A = 46000;
        gp.LP_R = 3200000; gp.LP_A = 6000000;
        gp.I = 16384;    gp.J = 1024;
    } else if (bits <= 214) {
        gp.B_R = 42000;  gp.B_A = 75000;
        gp.LP_R = 5500000; gp.LP_A = 10000000;
        gp.I = 16384;    gp.J = 1024;
    } else if (bits <= 232) {
        gp.B_R = 65000;  gp.B_A = 115000;
        gp.LP_R = 9000000; gp.LP_A = 16000000;
        gp.I = 16384;    gp.J = 1280;
    } else {
        gp.B_R = (u32)std::max(90000.0, std::round(1.5 * L_third));
        gp.B_A = (u32)std::max(155000.0, std::round(2.5 * L_third));
        gp.LP_R = std::min<u64>((u64)gp.B_R * 120ULL, (u64)gp.B_R * (u64)gp.B_R - 1);
        gp.LP_A = std::min<u64>((u64)gp.B_A * 120ULL, (u64)gp.B_A * (u64)gp.B_A - 1);
        gp.I = 16384;
        gp.J = (bits <= 264) ? 2048 : 3072;
    }
    gp.n_qchars = 32;
    return gp;
}

// =============================================================================
// 2. Direct LP-Column Relation Collector (CADO-NFS / msieve Filtering Model)
//    Keeps 100% of q-FF, q-PF, q-FP, AND q-PP (3LP) relations!
//    Exact cascading-singleton excess computation + SGE + Block Lanczos!
// =============================================================================

struct LPVertex {
    u8 side = 0; // 1 = rational LP, 2 = algebraic LP (p, r)
    u64 p = 0;
    u64 r = 0;
    bool operator==(const LPVertex& o) const {
        return side == o.side && p == o.p && r == o.r;
    }
};

struct LPVertexHash {
    size_t operator()(const LPVertex& v) const noexcept {
        u64 h = v.p * 0x9e3779b97f4a7c15ULL ^ (v.r * 0xbf58476d1ce4e5b9ULL) ^ ((u64)v.side << 56);
        return (size_t)(h ^ (h >> 31));
    }
};

struct RawGNFSRel {
    i64 a = 0;
    i64 b = 0;
    std::vector<std::pair<u32, u16>> r_exps; // RFB index -> exponent in |R(a,b)|
    u64 L_R = 1;                             // rational large prime (1 if none)
    std::vector<u32> base_parity_cols;       // sorted odd-parity cols in [0, n_base_cols)
    std::vector<u32> lp_ids;                 // 0..3 unique large-prime column IDs (sorted, dedup)
};

struct AcceptedGNFS {
    RawGNFSRel rel;
    std::vector<LPVertex> lp_verts;
};

struct DirectLPStore {
    size_t n_base_cols = 0;
    size_t max_raws = 3000000; // strict bounded RAM guard (< 750 MB even at extreme sizes)

    std::vector<RawGNFSRel> raws;
    std::unordered_map<LPVertex, u32, LPVertexHash> lp_to_id;

    size_t n_0lp = 0, n_1lp = 0, n_2lp = 0, n_3lp = 0;

    struct PairHash {
        size_t operator()(u128 k) const noexcept {
            u64 lo = (u64)k, hi = (u64)(k >> 64);
            lo ^= hi * 0x9e3779b97f4a7c15ULL + (lo << 6) + (lo >> 2);
            return (size_t)lo;
        }
    };
    std::unordered_set<u128, PairHash> seen_ab;

    explicit DirectLPStore(size_t base_cols, size_t cap = 3000000)
        : n_base_cols(base_cols), max_raws(cap) {}

    bool add_relation(RawGNFSRel&& rel, const std::vector<LPVertex>& lps) {
        if (rel.b <= 0 || raws.size() >= max_raws) return false;
        u128 ab_key = ((u128)(u64)rel.a << 64) | (u64)rel.b;
        if (!seen_ab.insert(ab_key).second) return false;

        rel.lp_ids.clear();
        rel.lp_ids.reserve(lps.size());
        for (const auto& lv : lps) {
            auto it = lp_to_id.find(lv);
            u32 id;
            if (it == lp_to_id.end()) {
                id = (u32)lp_to_id.size();
                lp_to_id.emplace(lv, id);
            } else {
                id = it->second;
            }
            rel.lp_ids.push_back(id);
        }
        std::sort(rel.lp_ids.begin(), rel.lp_ids.end());
        // Cancel any duplicate LP pairs (even exponent!)
        std::vector<u32> dedup;
        for (u32 id : rel.lp_ids) {
            if (!dedup.empty() && dedup.back() == id) dedup.pop_back();
            else dedup.push_back(id);
        }
        rel.lp_ids = std::move(dedup);

        size_t nl = rel.lp_ids.size();
        if (nl == 0) ++n_0lp;
        else if (nl == 1) ++n_1lp;
        else if (nl == 2) ++n_2lp;
        else ++n_3lp;

        raws.push_back(std::move(rel));
        return true;
    }

    // Exact cascading singleton pruning on LP columns: returns {excess, alive_raws, alive_lps}.
    // If out_alive_raws != nullptr, populates compacted surviving raw IDs and LP column map!
    struct PruneStats {
        i64 excess = 0;
        size_t alive_raws = 0;
        size_t alive_lps = 0;
    };

    PruneStats compute_excess(
        std::vector<u32>* out_alive_raws = nullptr,
        std::vector<int>* out_lp_col_map = nullptr
    ) const {
        const size_t n_r = raws.size();
        const size_t n_lp = lp_to_id.size();
        std::vector<u32> lp_deg(n_lp, 0), lp_xor(n_lp, 0);
        std::vector<u8> r_alive(n_r, 1);

        for (size_t r = 0; r < n_r; ++r) {
            for (u32 id : raws[r].lp_ids) {
                ++lp_deg[id];
                lp_xor[id] ^= (u32)r;
            }
        }

        std::vector<u32> q;
        q.reserve(n_lp / 2 + 16);
        for (size_t id = 0; id < n_lp; ++id) {
            if (lp_deg[id] == 1) q.push_back((u32)id);
        }

        size_t alive_r = n_r;
        for (size_t qi = 0; qi < q.size(); ++qi) {
            u32 id = q[qi];
            if (lp_deg[id] != 1) continue;
            u32 r = lp_xor[id];
            if (!r_alive[r]) continue;
            r_alive[r] = 0;
            --alive_r;
            for (u32 id2 : raws[r].lp_ids) {
                --lp_deg[id2];
                lp_xor[id2] ^= r;
                if (lp_deg[id2] == 1) q.push_back(id2);
            }
        }

        size_t alive_lp = 0;
        if (out_lp_col_map) out_lp_col_map->assign(n_lp, -1);
        for (size_t id = 0; id < n_lp; ++id) {
            if (lp_deg[id] > 0) {
                if (out_lp_col_map) (*out_lp_col_map)[id] = (int)(n_base_cols + alive_lp);
                ++alive_lp;
            }
        }
        if (out_alive_raws) {
            out_alive_raws->clear();
            out_alive_raws->reserve(alive_r);
            for (size_t r = 0; r < n_r; ++r) {
                if (r_alive[r]) out_alive_raws->push_back((u32)r);
            }
        }
        i64 ex = (i64)alive_r - (i64)(n_base_cols + alive_lp);
        return {ex, alive_r, alive_lp};
    }
};

// =============================================================================
// 3. Special-q Lattice Siever Workspace & Result Telemetry
// =============================================================================

struct GNFSResult {
    bool found = false;
    std::string p_str, q_str;
    int degree = 3;
    u64 a_d = 1;
    double skewness = 1.0;
    double alpha = 0.0;
    u32 B_R = 0, B_A = 0;
    size_t rfb_sz = 0, afb_sz = 0, base_cols = 0, total_cols = 0;
    size_t special_qs = 0;
    size_t cands = 0;
    size_t survivors = 0;
    size_t raw_rels = 0;
    size_t surviving_rels = 0;
    size_t surviving_lps = 0;
    size_t sge_cols = 0, sge_rows = 0, bl_iters = 0;
    bool used_bl = false;
    size_t sqrt_pairs = 0;
    size_t sqrt_lift_bits = 0;
    int threads = 1;
    double t_poly = 0.0;
    double t_fb = 0.0;
    double t_sieve = 0.0;
    double t_cof = 0.0;
    double t_la = 0.0;
    double t_sqrt = 0.0;
    double t_total = 0.0;
};

struct LatticeSieveWS {
    std::vector<u8> sieve_R, sieve_A;
    std::vector<u32> r_step, r_cur;
    std::vector<u32> a_step, a_cur;
    std::vector<std::vector<u32>> r_buckets, a_buckets;
    std::vector<u16> line_hits;
    std::vector<u16> surv_slot;
    std::vector<std::vector<u32>> hit_r_bps, hit_a_bps;
    Mpz tmp_R, tmp_F, tmp_term;
};

inline void eval_F_mpz(mpz_t out_F, const GNFSPoly& poly, i64 a, i64 b, mpz_t tmp_term) {
    const int d = poly.d;
    mpz_set(out_F, poly.a[d]);
    Mpz bpow(1ULL);
    for (int k = d - 1; k >= 0; --k) {
        mpz_mul_si(out_F, out_F, a);
        mpz_mul_si(bpow, bpow, b);
        mpz_mul(tmp_term, poly.a[k], bpow);
        mpz_add(out_F, out_F, tmp_term);
    }
}

inline double est_log2_F(const std::vector<double>& a_dbl, int d, double a, double b) {
    double val = a_dbl[d];
    double bp = 1.0;
    for (int k = d - 1; k >= 0; --k) {
        val = val * a;
        bp *= b;
        val += a_dbl[k] * bp;
    }
    return std::log2(std::max(1.0, std::fabs(val)));
}

GNFSResult factor_gnfs_native(
    const mpz_t mpN,
    int deg_override = 0,
    u32 BR_override = 0,
    u32 BA_override = 0,
    u32 I_override = 0,
    u32 J_override = 0,
    int n_threads = 1,
    double max_wall_s = 120.0
) {
    double t_start = now_sec();
    GNFSResult res;
    n_threads = std::clamp(n_threads, 1, 4);
    res.threads = n_threads;

    int bits = (int)mpz_sizeinbase(mpN, 2);
    auto gp = choose_gnfs_params(bits, deg_override);
    if (BR_override) gp.B_R = BR_override;
    if (BA_override) gp.B_A = BA_override;
    if (I_override) gp.I = I_override;
    if (J_override) gp.J = J_override;
    if (BR_override) gp.LP_R = std::min<u64>((u64)gp.B_R * 100ULL, (u64)gp.B_R * (u64)gp.B_R - 1);
    if (BA_override) gp.LP_A = std::min<u64>((u64)gp.B_A * 100ULL, (u64)gp.B_A * (u64)gp.B_A - 1);

    if (gp.I > 16384) gp.I = 16384;
    const u32 I = gp.I;
    const u32 W = 2 * I;
    const u32 J = gp.J;

    // 1. Deterministic Polynomial Selection
    double tp0 = now_sec();
    GNFSPoly poly = select_gnfs_poly(mpN, gp.degree);
    res.t_poly = now_sec() - tp0;
    res.degree = poly.d;
    res.a_d = poly.a_d_u64;
    res.skewness = poly.skewness;
    res.alpha = poly.alpha;
    res.B_R = gp.B_R;
    res.B_A = gp.B_A;

    std::vector<double> a_dbl((size_t)(poly.d + 1));
    for (int k = 0; k <= poly.d; ++k) a_dbl[k] = mpz_get_d(poly.a[k]);
    double m_dbl = mpz_get_d(poly.m);

    // 2. Build RFB, AFB, & 64 Quadratic Characters
    double tfb0 = now_sec();
    std::vector<u32> rfb_primes = primes_up_to(gp.B_R);
    std::vector<u32> rfb_roots(rfb_primes.size());
    std::vector<FastMod32> rfb_fmod(rfb_primes.size());
    for (size_t i = 0; i < rfb_primes.size(); ++i) {
        u32 p = rfb_primes[i];
        u64 g = gcd_u64(mpz_fdiv_ui(mpN, p), p);
        if (g > 1 && mpz_cmp_ui(mpN, g) > 0) {
            Mpz mf(g), mq;
            mpz_divexact(mq, mpN, mf);
            if (mpz_cmp(mf, mq) > 0) mpz_swap(mf, mq);
            res.found = true; res.p_str = mpz_to_str(mf); res.q_str = mpz_to_str(mq);
            res.t_total = now_sec() - t_start;
            return res;
        }
        rfb_roots[i] = (u32)mpz_fdiv_ui(poly.m, p);
        rfb_fmod[i] = FastMod32::make(p);
    }

    auto all_pa = primes_up_to(gp.B_A);
    std::vector<AFBIdeal> afb;
    afb.reserve(all_pa.size() + 64);
    for (u32 p : all_pa) {
        Poly64 fp = poly.reduce_f_mod(p);
        bool proj = (mpz_fdiv_ui(poly.a[poly.d], p) == 0);
        if (proj) afb.push_back({p, p, true});
        if (fp.deg() > 0) {
            auto rts = poly_find_roots_mod_p(fp, p);
            for (u64 r : rts) afb.push_back({p, (u32)r, false});
        }
    }
    std::vector<FastMod32> afb_fmod(afb.size());
    std::vector<u32> afb_p(afb.size());
    for (size_t i = 0; i < afb.size(); ++i) {
        afb_p[i] = afb[i].p;
        afb_fmod[i] = FastMod32::make(afb[i].p);
    }

    std::vector<QCharIdeal> qchars;
    qchars.reserve(gp.n_qchars);
    u64 q_cand = next_prime_u64(std::max<u64>(gp.LP_A + 1009, 1000003ULL));
    while (qchars.size() < gp.n_qchars) {
        if (mpz_fdiv_ui(poly.a[poly.d], q_cand) != 0) {
            Poly64 fq = poly.reduce_f_mod(q_cand);
            auto rts = poly_find_roots_mod_p(fq, q_cand);
            Poly64 dfq;
            dfq.c.resize((size_t)poly.d);
            for (int k = 1; k <= poly.d; ++k) {
                dfq.c[k - 1] = mulmod_u64((u64)k, (u64)mpz_fdiv_ui(poly.a[k], q_cand), q_cand);
            }
            dfq.trim();
            for (u64 r : rts) {
                if (poly_eval_mod(dfq, r, q_cand) != 0) {
                    qchars.push_back({q_cand, r});
                    if (qchars.size() >= gp.n_qchars) break;
                }
            }
        }
        q_cand = next_prime_u64(q_cand + 2);
    }

    res.t_fb = now_sec() - tfb0;
    const size_t R_sz = rfb_primes.size();
    const size_t A_sz = afb.size();
    const size_t r1_sz = poly.real_roots.size();
    const size_t Q_sz = qchars.size();

    // Place dense cols (parity, R-sign, real-roots, 32 qchars) FIRST in protected prefix < dense_protect!
    const u32 real_off = 2;
    const u32 qchar_off = real_off + (u32)r1_sz;
    const u32 rfb_off = qchar_off + (u32)Q_sz;
    const u32 afb_off = rfb_off + (u32)R_sz;
    const size_t n_base_cols = afb_off + A_sz;

    res.rfb_sz = R_sz;
    res.afb_sz = A_sz;
    res.base_cols = n_base_cols;

    const u32 min_sieve_pR = (bits >= 176) ? 23 : 11;
    const u32 min_sieve_pA = (bits >= 176) ? 29 : 11;

    size_t r_start_idx = 0, r_bkt_idx = R_sz;
    for (size_t i = 0; i < R_sz; ++i) {
        if (rfb_primes[i] < min_sieve_pR) r_start_idx = i + 1;
        if (r_bkt_idx == R_sz && rfb_primes[i] >= W) r_bkt_idx = i;
    }
    size_t a_start_idx = 0, a_bkt_idx = A_sz;
    for (size_t i = 0; i < A_sz; ++i) {
        if (afb[i].p < min_sieve_pA) a_start_idx = i + 1;
        if (a_bkt_idx == A_sz && afb[i].p >= W) a_bkt_idx = i;
    }

    // Overflow-free log scales + generous small-prime slack (captures high-alpha smooths!)
    const double lpR_bits = std::log2((double)gp.LP_R);
    const double lpA_bits = std::log2((double)gp.LP_A);
    const double fudgeR_bits = lpR_bits + ((min_sieve_pR >= 23) ? 11.0 : 8.0);
    const double fudgeA_bits = lpA_bits + ((min_sieve_pA >= 29) ? 13.5 : 9.5);
    const double est_R_bits = std::log2(std::max(2.0, m_dbl)) + std::log2((double)J) + 12.0;
    const double est_A_bits = (double)bits * 0.65 + 32.0;

    const double scaleR = std::min({2.0, 116.0 / std::max(1.0, est_R_bits - fudgeR_bits), 90.0 / std::max(1.0, fudgeR_bits)});
    const double scaleA = std::min({2.0, 116.0 / std::max(1.0, est_A_bits - fudgeA_bits), 90.0 / std::max(1.0, fudgeA_bits)});
    const int fudgeR_sc = (int)std::ceil(fudgeR_bits * scaleR);
    const int fudgeA_sc = (int)std::ceil(fudgeA_bits * scaleA);

    std::vector<u8> r_logw(R_sz), a_logw(A_sz);
    for (size_t i = 0; i < R_sz; ++i) r_logw[i] = (u8)std::max(1, (int)std::llround(std::log2((double)rfb_primes[i]) * scaleR));
    for (size_t i = 0; i < A_sz; ++i) a_logw[i] = (u8)std::max(1, (int)std::llround(std::log2((double)afb[i].p) * scaleA));

    struct SpecQ { u64 q; u64 r_q; };
    u64 sq_cur_p = next_prime_u64(gp.B_A + 1);
    std::vector<SpecQ> sq_queue;
    size_t sq_q_pos = 0;
    auto pop_next_sq = [&](SpecQ& out) -> bool {
        while (sq_q_pos >= sq_queue.size()) {
            sq_queue.clear();
            sq_q_pos = 0;
            if (sq_cur_p >= gp.LP_A) return false;
            if (mpz_fdiv_ui(poly.a[poly.d], sq_cur_p) != 0) {
                Poly64 fp = poly.reduce_f_mod(sq_cur_p);
                auto rts = poly_find_roots_mod_p(fp, sq_cur_p);
                for (u64 r : rts) sq_queue.push_back({sq_cur_p, r});
            }
            sq_cur_p = next_prime_u64(sq_cur_p + 2);
        }
        out = sq_queue[sq_q_pos++];
        return true;
    };

    const bool has_r_bkt = (r_bkt_idx < R_sz) && (R_sz - r_bkt_idx < 131072);
    const bool has_a_bkt = (a_bkt_idx < A_sz) && (A_sz - a_bkt_idx < 131072);
    const size_t r_small_end = has_r_bkt ? r_bkt_idx : R_sz;
    const size_t a_small_end = has_a_bkt ? a_bkt_idx : A_sz;

    struct SQStats {
        size_t cands = 0, survivors = 0;
        double t_sieve = 0.0, t_cof = 0.0;
        std::vector<AcceptedGNFS> accepted;
        void reset() { cands = survivors = 0; t_sieve = t_cof = 0.0; accepted.clear(); }
    };

    auto process_special_q = [&](const SpecQ& sq, SQStats& st, LatticeSieveWS& ws) {
        double ts0 = now_sec();
        i64 a0, b0, a1, b1;
        gauss_reduce_2d_skewed((i64)sq.q, (i64)sq.r_q, poly.skewness, a0, b0, a1, b1);

        ws.sieve_R.resize(W);
        ws.sieve_A.resize(W);
        if (ws.surv_slot.empty()) ws.surv_slot.assign(W, 0xFFFFU);

        ws.r_step.assign(r_small_end, UINT32_MAX);
        ws.r_cur.assign(r_small_end, UINT32_MAX);
        ws.a_step.assign(a_small_end, UINT32_MAX);
        ws.a_cur.assign(a_small_end, UINT32_MAX);

        if (has_r_bkt) {
            if (ws.r_buckets.size() < J + 1) ws.r_buckets.resize(J + 1);
            for (u32 j = 1; j <= J; ++j) ws.r_buckets[j].clear();
        }
        if (has_a_bkt) {
            if (ws.a_buckets.size() < J + 1) ws.a_buckets.resize(J + 1);
            for (u32 j = 1; j <= J; ++j) ws.a_buckets[j].clear();
        }

        const bool simple_lat = (b0 == 0 && b1 == 1 && a0 > 0 && a0 < (i64)0x7FFFFFFFLL);
        auto xform_root = [&](u32 p, u32 r, bool is_proj, const FastMod32& fm) -> u32 {
            u64 u0, u1;
            if (simple_lat) {
                if (is_proj) return UINT32_MAX; // b0 == 0 => u0 == 0
                u0 = fm.rem((u32)a0);
                if (u0 == 0) return UINT32_MAX;
                i64 a1r = a1 % (i64)p;
                if (a1r < 0) a1r += p;
                u1 = ((u64)a1r + p - r) % p;
            } else {
                i64 a0m = a0 % (i64)p; if (a0m < 0) a0m += p;
                i64 b0m = b0 % (i64)p; if (b0m < 0) b0m += p;
                i64 a1m = a1 % (i64)p; if (a1m < 0) a1m += p;
                i64 b1m = b1 % (i64)p; if (b1m < 0) b1m += p;
                if (is_proj) { u0 = (u64)b0m; u1 = (u64)b1m; }
                else {
                    u0 = ((u64)a0m + p - ((u64)r * (u64)b0m) % p) % p;
                    u1 = ((u64)a1m + p - ((u64)r * (u64)b1m) % p) % p;
                }
                if (u0 == 0) return UINT32_MAX;
            }
            u64 inv_u0 = modinv_u64(u0, p);
            u64 neg_u1 = (u1 == 0) ? 0 : (p - u1);
            return (u32)((neg_u1 * inv_u0) % p);
        };

        for (size_t idx = r_start_idx; idx < r_small_end; ++idx) {
            u32 p = rfb_primes[idx];
            u32 rp = xform_root(p, rfb_roots[idx], false, rfb_fmod[idx]);
            ws.r_step[idx] = rp;
            if (rp != UINT32_MAX) ws.r_cur[idx] = (I + rp) % p;
        }
        if (has_r_bkt) {
            for (size_t idx = r_bkt_idx; idx < R_sz; ++idx) {
                u32 p = rfb_primes[idx];
                u32 rp = xform_root(p, rfb_roots[idx], false, rfb_fmod[idx]);
                if (rp == UINT32_MAX) continue;
                u32 rel = (u32)(idx - r_bkt_idx);
                if (rp == 0) {
                    for (u32 j = 1; j <= J; ++j) ws.r_buckets[j].push_back((I << 17) | rel);
                } else {
                    u32 a2, b2, x1, bb1;
                    fk_reduce_basis(p, rp, W, a2, b2, x1, bb1);
                    u32 u = I, j = 0;
                    while (true) {
                        if (u >= x1) { u -= x1; j += bb1; }
                        else if (u + a2 < W) { u += a2; j += b2; }
                        else { u += a2 - x1; j += bb1 + b2; }
                        if (j > J) break;
                        ws.r_buckets[j].push_back((u << 17) | rel);
                    }
                }
            }
        }

        for (size_t idx = a_start_idx; idx < a_small_end; ++idx) {
            const auto& id = afb[idx];
            u32 rp = xform_root(id.p, id.r, id.is_proj, afb_fmod[idx]);
            ws.a_step[idx] = rp;
            if (rp != UINT32_MAX) ws.a_cur[idx] = (I + rp) % id.p;
        }
        if (has_a_bkt) {
            for (size_t idx = a_bkt_idx; idx < A_sz; ++idx) {
                const auto& id = afb[idx];
                u32 rp = xform_root(id.p, id.r, id.is_proj, afb_fmod[idx]);
                if (rp == UINT32_MAX) continue;
                u32 rel = (u32)(idx - a_bkt_idx);
                if (rp == 0) {
                    for (u32 j = 1; j <= J; ++j) ws.a_buckets[j].push_back((I << 17) | rel);
                } else {
                    u32 a2, b2, x1, bb1;
                    fk_reduce_basis(id.p, rp, W, a2, b2, x1, bb1);
                    u32 u = I, j = 0;
                    while (true) {
                        if (u >= x1) { u -= x1; j += bb1; }
                        else if (u + a2 < W) { u += a2; j += b2; }
                        else { u += a2 - x1; j += bb1 + b2; }
                        if (j > J) break;
                        ws.a_buckets[j].push_back((u << 17) | rel);
                    }
                }
            }
        }

        const double log2_q = std::log2((double)sq.q);
        const u8* __restrict r_lwb = has_r_bkt ? (r_logw.data() + r_bkt_idx) : nullptr;
        const u8* __restrict a_lwb = has_a_bkt ? (a_logw.data() + a_bkt_idx) : nullptr;
        const u32 SUB_W = W >> 2;
        const u32* __restrict rpr = rfb_primes.data();
        const u32* __restrict apr = afb_p.data();
        const u8* __restrict rlw = r_logw.data();
        const u8* __restrict alw = a_logw.data();

        st.t_sieve += now_sec() - ts0;

        for (u32 j = 1; j <= J; ++j) {
            double tsl0 = now_sec();
            st.cands += W;

            u8* __restrict sR = ws.sieve_R.data();
            u8* __restrict sA = ws.sieve_A.data();

            for (u32 sb = 0; sb < 4; ++sb) {
                i64 i_lo = (i64)(sb * SUB_W) - (i64)I;
                i64 i_hi = i_lo + (i64)SUB_W - 1;
                i64 i_md = (i_lo + i_hi) >> 1;

                auto r_bits_at = [&](i64 iv) {
                    double av = (double)iv * (double)a0 + (double)j * (double)a1;
                    double bv = (double)iv * (double)b0 + (double)j * (double)b1;
                    return std::log2(std::max(1.0, std::fabs(av - bv * m_dbl)));
                };
                auto a_bits_at = [&](i64 iv) {
                    double av = (double)iv * (double)a0 + (double)j * (double)a1;
                    double bv = (double)iv * (double)b0 + (double)j * (double)b1;
                    return std::max(1.0, est_log2_F(a_dbl, poly.d, av, bv) - log2_q);
                };

                double rb = std::max({r_bits_at(i_lo), r_bits_at(i_md), r_bits_at(i_hi), 2.0});
                double ab = std::max({a_bits_at(i_lo), a_bits_at(i_md), a_bits_at(i_hi), 2.0});
                int thR = std::clamp((int)std::llround(rb * scaleR) - fudgeR_sc, 4, 124);
                int thA = std::clamp((int)std::llround(ab * scaleA) - fudgeA_sc, 4, 124);
                std::memset(sR + sb * SUB_W, (u8)(128 - thR), SUB_W);
                std::memset(sA + sb * SUB_W, (u8)(128 - thA), SUB_W);
            }

            // 4x unrolled small-prime sieve loops on both sides!
            for (size_t idx = r_start_idx; idx < r_small_end; ++idx) {
                u32 pos = ws.r_cur[idx];
                if (pos == UINT32_MAX) continue;
                u32 p = rpr[idx];
                u8 w = rlw[idx];
                if (p < 2048) {
                    u32 p4 = p << 2;
                    u32 lim = (W > p4) ? (W - p4) : 0;
                    while (pos < lim) {
                        sR[pos] = (u8)(sR[pos] + w);
                        sR[pos + p] = (u8)(sR[pos + p] + w);
                        sR[pos + (p << 1)] = (u8)(sR[pos + (p << 1)] + w);
                        sR[pos + p * 3] = (u8)(sR[pos + p * 3] + w);
                        pos += p4;
                    }
                }
                while (pos < W) { sR[pos] = (u8)(sR[pos] + w); pos += p; }
            }
            if (has_r_bkt) {
                for (u32 e : ws.r_buckets[j]) {
                    u32 u = e >> 17;
                    sR[u] = (u8)(sR[u] + r_lwb[e & 0x1FFFFU]);
                }
            }

            for (size_t idx = a_start_idx; idx < a_small_end; ++idx) {
                u32 pos = ws.a_cur[idx];
                if (pos == UINT32_MAX) continue;
                u32 p = apr[idx];
                u8 w = alw[idx];
                if (p < 2048) {
                    u32 p4 = p << 2;
                    u32 lim = (W > p4) ? (W - p4) : 0;
                    while (pos < lim) {
                        sA[pos] = (u8)(sA[pos] + w);
                        sA[pos + p] = (u8)(sA[pos + p] + w);
                        sA[pos + (p << 1)] = (u8)(sA[pos + (p << 1)] + w);
                        sA[pos + p * 3] = (u8)(sA[pos + p * 3] + w);
                        pos += p4;
                    }
                }
                while (pos < W) { sA[pos] = (u8)(sA[pos] + w); pos += p; }
            }
            if (has_a_bkt) {
                for (u32 e : ws.a_buckets[j]) {
                    u32 u = e >> 17;
                    sA[u] = (u8)(sA[u] + a_lwb[e & 0x1FFFFU]);
                }
            }

            // 8-byte simultaneous dual-side SWAR MSB scan!
            ws.line_hits.clear();
            const u64* wR = reinterpret_cast<const u64*>(sR);
            const u64* wA = reinterpret_cast<const u64*>(sA);
            const u32 nwords = W >> 3;
            for (u32 wi = 0; wi < nwords; ++wi) {
                u64 both = wR[wi] & wA[wi] & 0x8080808080808080ULL;
                if (__builtin_expect(both != 0, 0)) {
                    u32 base = wi << 3;
                    while (both) {
                        int bit = __builtin_ctzll(both);
                        both &= both - 1;
                        ws.line_hits.push_back((u16)(base + (u32)(bit >> 3)));
                    }
                }
            }
            st.t_sieve += now_sec() - tsl0;

            const size_t nh = ws.line_hits.size();
            if (nh > 0) {
                double tc0 = now_sec();
                st.survivors += nh;

                if (has_r_bkt || has_a_bkt) {
                    if (ws.hit_r_bps.size() < nh) ws.hit_r_bps.resize(nh);
                    if (ws.hit_a_bps.size() < nh) ws.hit_a_bps.resize(nh);
                    for (size_t h = 0; h < nh; ++h) {
                        ws.surv_slot[ws.line_hits[h]] = (u16)h;
                        ws.hit_r_bps[h].clear();
                        ws.hit_a_bps[h].clear();
                    }
                    if (has_r_bkt) {
                        for (u32 e : ws.r_buckets[j]) {
                            u16 sl = ws.surv_slot[e >> 17];
                            if (__builtin_expect(sl != 0xFFFFU, 0)) {
                                ws.hit_r_bps[sl].push_back((u32)(r_bkt_idx + (e & 0x1FFFFU)));
                            }
                        }
                    }
                    if (has_a_bkt) {
                        for (u32 e : ws.a_buckets[j]) {
                            u16 sl = ws.surv_slot[e >> 17];
                            if (__builtin_expect(sl != 0xFFFFU, 0)) {
                                ws.hit_a_bps[sl].push_back((u32)(a_bkt_idx + (e & 0x1FFFFU)));
                            }
                        }
                    }
                    for (size_t h = 0; h < nh; ++h) ws.surv_slot[ws.line_hits[h]] = 0xFFFFU;
                }

                for (size_t h = 0; h < nh; ++h) {
                    u32 u = ws.line_hits[h];
                    i64 iv = (i64)u - (i64)I;
                    if (gcd_u64((u64)std::llabs(iv), (u64)j) != 1) continue;

                    i64 a = iv * a0 + (i64)j * a1;
                    i64 b = iv * b0 + (i64)j * b1;
                    if (b == 0) continue;
                    if (b < 0) { a = -a; b = -b; }
                    if (gcd_u64((u64)std::llabs(a), (u64)b) != 1) continue;

                    // --- Rational side: R(a, b) = a - b * m ---
                    mpz_mul_si(ws.tmp_R, poly.m, b);
                    mpz_neg(ws.tmp_R, ws.tmp_R);
                    if (a >= 0) mpz_add_ui(ws.tmp_R, ws.tmp_R, (unsigned long)a);
                    else mpz_sub_ui(ws.tmp_R, ws.tmp_R, (unsigned long)(-a));
                    if (mpz_sgn(ws.tmp_R) == 0) continue;
                    u8 r_sgn = (mpz_sgn(ws.tmp_R) < 0) ? 1 : 0;
                    mpz_abs(ws.tmp_R, ws.tmp_R);

                    std::vector<std::pair<u32, u16>> r_exps;
                    r_exps.reserve(24);
                    mp_bitcnt_t tz2 = mpz_scan1(ws.tmp_R, 0);
                    if (tz2 > 0) {
                        mpz_fdiv_q_2exp(ws.tmp_R, ws.tmp_R, tz2);
                        r_exps.push_back({0, (u16)tz2});
                    }
                    for (size_t idx = 1; idx < r_start_idx; ++idx) {
                        u32 p = rpr[idx];
                        if (mpz_divisible_ui_p(ws.tmp_R, p)) {
                            u16 e = 0;
                            do { mpz_divexact_ui(ws.tmp_R, ws.tmp_R, p); ++e; } while (mpz_divisible_ui_p(ws.tmp_R, p));
                            r_exps.push_back({(u32)idx, e});
                        }
                    }
                    for (size_t idx = r_start_idx; idx < r_small_end; ++idx) {
                        u32 p = rpr[idx];
                        u32 cur = ws.r_cur[idx];
                        bool hit = (cur == UINT32_MAX) ? (mpz_divisible_ui_p(ws.tmp_R, p) != 0)
                                                       : (rfb_fmod[idx].rem(u) == cur);
                        if (hit && mpz_divisible_ui_p(ws.tmp_R, p)) {
                            u16 e = 0;
                            do { mpz_divexact_ui(ws.tmp_R, ws.tmp_R, p); ++e; } while (mpz_divisible_ui_p(ws.tmp_R, p));
                            r_exps.push_back({(u32)idx, e});
                            if (mpz_cmp_ui(ws.tmp_R, 1) == 0) break;
                        }
                    }
                    if (has_r_bkt && mpz_cmp_ui(ws.tmp_R, 1) > 0) {
                        for (u32 idx : ws.hit_r_bps[h]) {
                            u32 p = rpr[idx];
                            if (mpz_divisible_ui_p(ws.tmp_R, p)) {
                                u16 e = 0;
                                do { mpz_divexact_ui(ws.tmp_R, ws.tmp_R, p); ++e; } while (mpz_divisible_ui_p(ws.tmp_R, p));
                                r_exps.push_back({idx, e});
                            }
                        }
                    }
                    if (!mpz_fits_ulong_p(ws.tmp_R)) continue;
                    u64 cof_R = mpz_get_ui(ws.tmp_R);
                    if (cof_R > 1 && cof_R <= gp.B_R) {
                        auto it = std::lower_bound(rfb_primes.begin(), rfb_primes.end(), (u32)cof_R);
                        if (it != rfb_primes.end() && *it == (u32)cof_R) {
                            r_exps.push_back({(u32)(it - rfb_primes.begin()), 1});
                            cof_R = 1;
                        }
                    }
                    if (cof_R > gp.LP_R) continue;
                    if (cof_R > gp.B_R && !is_prime_u64(cof_R)) continue;

                    // --- Algebraic side: F(a, b) ---
                    eval_F_mpz(ws.tmp_F, poly, a, b, ws.tmp_term);
                    if (mpz_sgn(ws.tmp_F) == 0) continue;
                    mpz_abs(ws.tmp_F, ws.tmp_F);

                    u16 e_q = 0;
                    while (mpz_divisible_ui_p(ws.tmp_F, sq.q)) {
                        mpz_divexact_ui(ws.tmp_F, ws.tmp_F, sq.q);
                        ++e_q;
                    }
                    if (e_q == 0) continue;

                    std::vector<u32> a_odd_cols;
                    a_odd_cols.reserve(24);
                    for (size_t idx = 0; idx < a_start_idx; ++idx) {
                        const auto& id = afb[idx];
                        bool matches = id.is_proj ? (b % (i64)id.p == 0)
                                                  : ((a - (i64)id.r * b) % (i64)id.p == 0);
                        if (matches && mpz_divisible_ui_p(ws.tmp_F, id.p)) {
                            u16 e = 0;
                            do { mpz_divexact_ui(ws.tmp_F, ws.tmp_F, id.p); ++e; } while (mpz_divisible_ui_p(ws.tmp_F, id.p));
                            if (e & 1) a_odd_cols.push_back(afb_off + (u32)idx);
                        }
                    }
                    for (size_t idx = a_start_idx; idx < a_small_end; ++idx) {
                        const auto& id = afb[idx];
                        u32 cur = ws.a_cur[idx];
                        bool hit = (cur == UINT32_MAX)
                            ? (id.is_proj ? (b % (i64)id.p == 0) : ((a - (i64)id.r * b) % (i64)id.p == 0))
                            : (afb_fmod[idx].rem(u) == cur);
                        if (hit && mpz_divisible_ui_p(ws.tmp_F, id.p)) {
                            u16 e = 0;
                            do { mpz_divexact_ui(ws.tmp_F, ws.tmp_F, id.p); ++e; } while (mpz_divisible_ui_p(ws.tmp_F, id.p));
                            if (e & 1) a_odd_cols.push_back(afb_off + (u32)idx);
                            if (mpz_cmp_ui(ws.tmp_F, 1) == 0) break;
                        }
                    }
                    if (has_a_bkt && mpz_cmp_ui(ws.tmp_F, 1) > 0) {
                        for (u32 idx : ws.hit_a_bps[h]) {
                            const auto& id = afb[idx];
                            if (mpz_divisible_ui_p(ws.tmp_F, id.p)) {
                                u16 e = 0;
                                do { mpz_divexact_ui(ws.tmp_F, ws.tmp_F, id.p); ++e; } while (mpz_divisible_ui_p(ws.tmp_F, id.p));
                                if (e & 1) a_odd_cols.push_back(afb_off + idx);
                            }
                        }
                    }
                    if (!mpz_fits_ulong_p(ws.tmp_F)) continue;
                    u64 cof_A = mpz_get_ui(ws.tmp_F);
                    if (cof_A > 1 && cof_A <= gp.B_A) {
                        auto it = std::lower_bound(afb.begin(), afb.end(), (u32)cof_A,
                                                   [](const AFBIdeal& x, u32 val) { return x.p < val; });
                        bool matched_afb = false;
                        while (it != afb.end() && it->p == (u32)cof_A) {
                            bool m_ok = it->is_proj ? (b % (i64)it->p == 0)
                                                    : ((a - (i64)it->r * b) % (i64)it->p == 0);
                            if (m_ok) {
                                a_odd_cols.push_back(afb_off + (u32)(it - afb.begin()));
                                cof_A = 1;
                                matched_afb = true;
                                break;
                            }
                            ++it;
                        }
                        if (!matched_afb) continue;
                    }
                    if (cof_A > gp.LP_A) continue;
                    if (cof_A > 1 && !is_prime_u64(cof_A)) continue;

                    // Keep ALL 0, 1, 2, AND 3 large primes (q-FF, q-PF, q-FP, AND q-PP!)
                    std::vector<LPVertex> lps;
                    lps.reserve(3);
                    if (cof_R > 1) lps.push_back(LPVertex{1, cof_R, 0});
                    if (e_q & 1) lps.push_back(LPVertex{2, sq.q, sq.r_q});
                    if (cof_A > 1) {
                        u64 b_mod = (u64)b % cof_A;
                        u64 r_A = (b_mod == 0) ? cof_A
                            : mulmod_u64((u64)((a % (i64)cof_A + (i64)cof_A) % (i64)cof_A), modinv_u64(b_mod, cof_A), cof_A);
                        lps.push_back(LPVertex{2, cof_A, r_A});
                    }

                    std::sort(r_exps.begin(), r_exps.end());
                    std::vector<u32> pcols;
                    pcols.reserve(2 + r1_sz + Q_sz / 2 + r_exps.size() + a_odd_cols.size());
                    pcols.push_back(0);
                    if (r_sgn) pcols.push_back(1);
                    for (size_t k = 0; k < r1_sz; ++k) {
                        if ((long double)a - (long double)b * poly.real_roots[k] < 0.0L) {
                            pcols.push_back(real_off + (u32)k);
                        }
                    }
                    bool qchar_ok = true;
                    for (size_t k = 0; k < Q_sz; ++k) {
                        u64 q = qchars[k].q, s = qchars[k].s;
                        u64 am = (u64)((a % (i64)q + (i64)q) % (i64)q);
                        u64 bm = (u64)b % q;
                        u64 val = (am + q - mulmod_u64(bm, s, q)) % q;
                        if (val == 0) { qchar_ok = false; break; }
                        if (legendre_u64(val, q) == -1) pcols.push_back(qchar_off + (u32)k);
                    }
                    if (!qchar_ok) continue;
                    for (const auto& [ridx, e] : r_exps) {
                        if (e & 1) pcols.push_back(rfb_off + ridx);
                    }
                    std::sort(a_odd_cols.begin(), a_odd_cols.end());
                    for (u32 c : a_odd_cols) {
                        if (!pcols.empty() && pcols.back() == c) pcols.pop_back();
                        else pcols.push_back(c);
                    }

                    st.accepted.push_back({RawGNFSRel{a, b, std::move(r_exps), cof_R, std::move(pcols), {}}, std::move(lps)});
                }
                st.t_cof += now_sec() - tc0;
            }

            double tadv0 = now_sec();
            for (size_t idx = r_start_idx; idx < r_small_end; ++idx) {
                u32 c = ws.r_cur[idx];
                if (c == UINT32_MAX) continue;
                u32 p = rpr[idx];
                c += ws.r_step[idx];
                if (c >= p) c -= p;
                ws.r_cur[idx] = c;
            }
            for (size_t idx = a_start_idx; idx < a_small_end; ++idx) {
                u32 c = ws.a_cur[idx];
                if (c == UINT32_MAX) continue;
                u32 p = apr[idx];
                c += ws.a_step[idx];
                if (c >= p) c -= p;
                ws.a_cur[idx] = c;
            }
            st.t_sieve += now_sec() - tadv0;
        }
    };

    // 3. Wave-Parallel Special-q Collection + Periodic Exact Singleton-Pruned Excess Check
    DirectLPStore store(n_base_cols, 3000000);
    const i64 target_excess = 64;
    const size_t check_interval = (size_t)std::max(8, n_threads * 4);
    size_t sqs_since_check = 0;
    DirectLPStore::PruneStats pstat{};

    auto maybe_done = [&]() -> bool {
        if (store.raws.size() < n_base_cols + (size_t)target_excess) return false;
        if (sqs_since_check < check_interval) return false;
        sqs_since_check = 0;
        pstat = store.compute_excess();
        return pstat.excess >= target_excess;
    };

    if (n_threads == 1) {
        LatticeSieveWS ws;
        SQStats st;
        SpecQ sq;
        while ((now_sec() - t_start) < max_wall_s) {
            if (!pop_next_sq(sq)) break;
            ++res.special_qs;
            ++sqs_since_check;
            st.reset();
            process_special_q(sq, st, ws);
            res.cands += st.cands;
            res.survivors += st.survivors;
            res.t_sieve += st.t_sieve;
            res.t_cof += st.t_cof;
            for (auto& acc : st.accepted) store.add_relation(std::move(acc.rel), acc.lp_verts);
            if (maybe_done()) break;
        }
    } else {
        std::vector<SpecQ> wave((size_t)n_threads);
        std::vector<SQStats> wstats((size_t)n_threads);
        size_t wave_len = 0;
        std::atomic<u64> wave_epoch{0};
        std::atomic<int> wave_done{0};
        bool pool_stop = false;

        std::vector<std::thread> pool;
        pool.reserve((size_t)(n_threads - 1));
        for (int t = 1; t < n_threads; ++t) {
            pool.emplace_back([&, t]() {
                LatticeSieveWS ws;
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
                        process_special_q(wave[t], wstats[t], ws);
                    }
                    wave_done.fetch_add(1, std::memory_order_release);
                }
            });
        }

        LatticeSieveWS main_ws;
        while ((now_sec() - t_start) < max_wall_s) {
            wave_len = 0;
            for (int t = 0; t < n_threads; ++t) {
                if (!pop_next_sq(wave[wave_len])) break;
                ++res.special_qs;
                ++sqs_since_check;
                ++wave_len;
            }
            if (wave_len == 0) break;

            double tw0 = now_sec();
            wave_done.store(0, std::memory_order_relaxed);
            wave_epoch.fetch_add(1, std::memory_order_release);
            wstats[0].reset();
            process_special_q(wave[0], wstats[0], main_ws);
            while (wave_done.load(std::memory_order_acquire) < n_threads - 1) {
                std::this_thread::yield();
            }
            double tw_wall = now_sec() - tw0;

            double sum_s = 0.0, sum_c = 0.0;
            for (size_t t = 0; t < wave_len; ++t) {
                res.cands += wstats[t].cands;
                res.survivors += wstats[t].survivors;
                sum_s += wstats[t].t_sieve;
                sum_c += wstats[t].t_cof;
                for (auto& acc : wstats[t].accepted) store.add_relation(std::move(acc.rel), acc.lp_verts);
            }
            double denom = std::max(1e-9, sum_s + sum_c);
            res.t_sieve += tw_wall * (sum_s / denom);
            res.t_cof += tw_wall * (sum_c / denom);
            if (maybe_done()) break;
        }

        pool_stop = true;
        wave_epoch.fetch_add(1, std::memory_order_release);
        for (auto& th : pool) th.join();
    }

    // 4. Final Singleton Prune + Sparse Linear Algebra (SGE + Montgomery Block Lanczos!)
    std::vector<u32> alive_raws;
    std::vector<int> lp_col_map;
    pstat = store.compute_excess(&alive_raws, &lp_col_map);
    res.raw_rels = store.raws.size();
    res.surviving_rels = pstat.alive_raws;
    res.surviving_lps = pstat.alive_lps;
    const size_t total_cols = n_base_cols + pstat.alive_lps;
    res.total_cols = total_cols;

    if (pstat.excess <= 0) {
        res.t_total = now_sec() - t_start;
        return res;
    }

    std::vector<std::vector<u32>> mat_rows(alive_raws.size());
    for (size_t r = 0; r < alive_raws.size(); ++r) {
        const auto& rr = store.raws[alive_raws[r]];
        auto& row = mat_rows[r];
        row.reserve(rr.base_parity_cols.size() + rr.lp_ids.size());
        row = rr.base_parity_cols;
        for (u32 lid : rr.lp_ids) {
            int col = lp_col_map[lid];
            assert(col >= (int)n_base_cols);
            row.push_back((u32)col);
        }
        std::sort(row.begin(), row.end());
    }

    auto la = solve_gf2_sparse(total_cols, mat_rows, 32, n_threads);
    res.t_la = la.la_s;
    res.sge_cols = la.active_cols_after_sge;
    res.sge_rows = la.active_rows_after_sge;
    res.bl_iters = la.bl_iters;
    res.used_bl = la.used_block_lanczos;

    // 5. Rational + Exact Quadratic Hensel Algebraic Square Root!
    double tsq0 = now_sec();
    Mpz fprime_m(0ULL);
    for (int k = poly.d; k >= 1; --k) {
        mpz_mul(fprime_m, fprime_m, poly.m_hat);
        mpz_addmul_ui(fprime_m, poly.a_hat[k], (unsigned long)k);
        mpz_mod(fprime_m, fprime_m, mpN);
    }

    std::vector<u32> rfb_tot_exps(R_sz, 0);
    for (const auto& nv : la.null_vecs) {
        if (nv.empty() || (nv.size() & 1)) continue;

        std::fill(rfb_tot_exps.begin(), rfb_tot_exps.end(), 0);
        std::unordered_map<u64, u32> rlp_counts;
        std::vector<std::pair<i64, i64>> rel_pairs;
        rel_pairs.reserve(nv.size());

        for (u32 m_idx : nv) {
            const auto& rr = store.raws[alive_raws[m_idx]];
            rel_pairs.push_back({rr.a, rr.b});
            for (const auto& [ridx, e] : rr.r_exps) rfb_tot_exps[ridx] += e;
            if (rr.L_R > 1) ++rlp_counts[rr.L_R];
        }

        bool rat_even = true;
        for (size_t i = 0; i < R_sz; ++i) { if (rfb_tot_exps[i] & 1) { rat_even = false; break; } }
        for (const auto& [lp, cnt] : rlp_counts) { if (cnt & 1) { rat_even = false; break; } }
        if (!rat_even) continue;

        Mpz Y(1ULL), p_pow, p_base;
        for (size_t i = 0; i < R_sz; ++i) {
            u32 e = rfb_tot_exps[i];
            if (e) {
                mpz_set_ui(p_base, rfb_primes[i]);
                mpz_powm_ui(p_pow, p_base, e >> 1, mpN);
                mpz_mul(Y, Y, p_pow);
                mpz_mod(Y, Y, mpN);
            }
        }
        for (const auto& [lp, cnt] : rlp_counts) {
            mpz_set_ui(p_base, lp);
            mpz_powm_ui(p_pow, p_base, cnt >> 1, mpN);
            mpz_mul(Y, Y, p_pow);
            mpz_mod(Y, Y, mpN);
        }

        Mpz ad_half, W_val;
        mpz_powm_ui(ad_half, poly.a[poly.d], rel_pairs.size() >> 1, mpN);
        mpz_mul(W_val, fprime_m, ad_half);
        mpz_mod(W_val, W_val, mpN);
        mpz_mul(W_val, W_val, Y);
        mpz_mod(W_val, W_val, mpN);

        auto sqres = compute_algebraic_sqrt_hensel(poly, mpN, rel_pairs);
        if (!sqres.ok) continue;
        res.sqrt_pairs = rel_pairs.size();
        res.sqrt_lift_bits = sqres.lift_bits;

        Mpz X_val, X2, W2, diff, g, other;
        mpz_set_str(X_val, sqres.X_modN.c_str(), 10);
        mpz_mul(X2, X_val, X_val); mpz_mod(X2, X2, mpN);
        mpz_mul(W2, W_val, W_val); mpz_mod(W2, W2, mpN);
        if (mpz_cmp(X2, W2) != 0) continue;

        mpz_sub(diff, X_val, W_val);
        mpz_gcd(g, diff, mpN);
        if (mpz_cmp_ui(g, 1) > 0 && mpz_cmp(g, mpN) < 0) {
            mpz_divexact(other, mpN, g);
            if (mpz_cmp(g, other) > 0) mpz_swap(g, other);
            res.found = true;
            res.p_str = mpz_to_str(g);
            res.q_str = mpz_to_str(other);
            break;
        }
        mpz_add(diff, X_val, W_val);
        mpz_gcd(g, diff, mpN);
        if (mpz_cmp_ui(g, 1) > 0 && mpz_cmp(g, mpN) < 0) {
            mpz_divexact(other, mpN, g);
            if (mpz_cmp(g, other) > 0) mpz_swap(g, other);
            res.found = true;
            res.p_str = mpz_to_str(g);
            res.q_str = mpz_to_str(other);
            break;
        }
    }
    res.t_sqrt = now_sec() - tsq0;
    res.t_total = now_sec() - t_start;
    return res;
}

bool verify_gnfs_res(const mpz_t mpN, const mpz_t p_exp, const mpz_t q_exp, const GNFSResult& r) {
    if (!r.found) return false;
    Mpz gp, gq, prod;
    mpz_set_str(gp, r.p_str.c_str(), 10);
    mpz_set_str(gq, r.q_str.c_str(), 10);
    mpz_mul(prod, gp, gq);
    bool ok = (mpz_cmp_ui(gp, 1) > 0 && mpz_cmp_ui(gq, 1) > 0 && mpz_cmp(prod, mpN) == 0);
    if (p_exp && q_exp) {
        ok = ok && (mpz_cmp(gp, p_exp) == 0 && mpz_cmp(gq, q_exp) == 0);
    }
    return ok;
}

void print_json(const mpz_t mpN, const mpz_t p_exp, const mpz_t q_exp, int bits, int seed, bool safe, const GNFSResult& r) {
    bool ok = verify_gnfs_res(mpN, p_exp, q_exp, r);
    std::printf(
        "{\"bits\":%d,\"seed\":%d,\"safe\":%s,\"N\":\"%s\",\"p\":\"%s\",\"q\":\"%s\","
        "\"method\":\"GNFS(d=%d,%dT)\",\"ok\":%s,\"threads\":%d,\"degree\":%d,"
        "\"a_d\":%llu,\"skew\":%.1f,\"alpha\":%.3f,\"B_R\":%u,\"B_A\":%u,"
        "\"rfb\":%zu,\"afb\":%zu,\"base_cols\":%zu,\"total_cols\":%zu,\"special_qs\":%zu,"
        "\"cands\":%zu,\"survivors\":%zu,\"raw_rels\":%zu,\"surv_rels\":%zu,\"surv_lps\":%zu,"
        "\"la_method\":\"%s\",\"sge_cols\":%zu,\"sge_rows\":%zu,\"bl_iters\":%zu,"
        "\"sqrt_pairs\":%zu,\"sqrt_bits\":%zu,"
        "\"t_poly_ms\":%.3f,\"t_fb_ms\":%.3f,\"t_sieve_ms\":%.3f,\"t_cof_ms\":%.3f,"
        "\"t_la_ms\":%.3f,\"t_sqrt_ms\":%.3f,\"t_total_ms\":%.3f,\"peak_rss_mb\":%.2f}\n",
        bits, seed, safe ? "true" : "false",
        mpz_to_str(mpN).c_str(), r.p_str.c_str(), r.q_str.c_str(),
        r.degree, r.threads, ok ? "true" : "false", r.threads, r.degree,
        (unsigned long long)r.a_d, r.skewness, r.alpha, r.B_R, r.B_A,
        r.rfb_sz, r.afb_sz, r.base_cols, r.total_cols, r.special_qs,
        r.cands, r.survivors, r.raw_rels, r.surviving_rels, r.surviving_lps,
        r.used_bl ? "block_lanczos" : "dense_sge", r.sge_cols, r.sge_rows, r.bl_iters,
        r.sqrt_pairs, r.sqrt_lift_bits,
        r.t_poly * 1e3, r.t_fb * 1e3, r.t_sieve * 1e3, r.t_cof * 1e3,
        r.t_la * 1e3, r.t_sqrt * 1e3, r.t_total * 1e3, peak_rss_mb()
    );
    std::fflush(stdout);
}

} // namespace

int main(int argc, char** argv) {
    std::string single_N;
    int min_bits = 128, max_bits = 192, step = 32, seeds = 1;
    int threads = 1, deg = 0;
    u32 BR = 0, BA = 0, I_ov = 0, J_ov = 0;
    double max_wall_s = 120.0;
    bool safe_primes = true, json_out = false;

    for (int i = 1; i < argc; ++i) {
        std::string a = argv[i];
        if (a == "--single" && i + 1 < argc) single_N = argv[++i];
        else if (a == "--min-bits" && i + 1 < argc) min_bits = std::atoi(argv[++i]);
        else if (a == "--max-bits" && i + 1 < argc) max_bits = std::atoi(argv[++i]);
        else if (a == "--step" && i + 1 < argc) step = std::atoi(argv[++i]);
        else if (a == "--seeds" && i + 1 < argc) seeds = std::atoi(argv[++i]);
        else if (a == "--threads" && i + 1 < argc) threads = std::atoi(argv[++i]);
        else if (a == "--deg" && i + 1 < argc) deg = std::atoi(argv[++i]);
        else if (a == "--BR" && i + 1 < argc) BR = (u32)std::atoi(argv[++i]);
        else if (a == "--BA" && i + 1 < argc) BA = (u32)std::atoi(argv[++i]);
        else if (a == "--I" && i + 1 < argc) I_ov = (u32)std::atoi(argv[++i]);
        else if (a == "--J" && i + 1 < argc) J_ov = (u32)std::atoi(argv[++i]);
        else if (a == "--max-sec" && i + 1 < argc) max_wall_s = std::atof(argv[++i]);
        else if (a == "--regular") safe_primes = false;
        else if (a == "--safe") safe_primes = true;
        else if (a == "--json") json_out = true;
    }

    if (!single_N.empty()) {
        Mpz mpN;
        mpz_set_str(mpN, single_N.c_str(), 10);
        int nb = (int)mpz_sizeinbase(mpN, 2);
        auto r = factor_gnfs_native(mpN, deg, BR, BA, I_ov, J_ov, threads, max_wall_s);
        bool ok = verify_gnfs_res(mpN, nullptr, nullptr, r);
        if (json_out) {
            print_json(mpN, nullptr, nullptr, nb, 0, safe_primes, r);
        } else {
            std::printf("GNFS(%db, d=%d, %dT) ad=%llu sk=%.1f al=%.2f | bcols=%zu tcols=%zu sqs=%zu raw=%zu surv=%zu | "
                        "poly=%.1fms sieve=%.1fms cof=%.1fms la=%.1fms sqrt=%.1fms(%zup) TOTAL=%.1fms rss=%.1fMB [%s]\n",
                        nb, r.degree, r.threads, (unsigned long long)r.a_d, r.skewness, r.alpha,
                        r.base_cols, r.total_cols, r.special_qs, r.raw_rels, r.surviving_rels,
                        r.t_poly * 1e3, r.t_sieve * 1e3, r.t_cof * 1e3, r.t_la * 1e3,
                        r.t_sqrt * 1e3, r.sqrt_pairs, r.t_total * 1e3, peak_rss_mb(), ok ? "OK" : "FAIL");
        }
        return ok ? 0 : 1;
    }

    if (!json_out) {
        std::printf("%4s | %4s | %3s | %4s | %6s | %6s | %5s | %6s | %7s | %7s | %8s | %7s | %7s | %7s | %9s | %s\n",
                    "bits", "seed", "deg", "ad", "bcols", "sgeC", "sqs", "candsM", "survR",
                    "poly_ms", "sieve_ms", "cof_ms", "la_ms", "sqrt_ms", "total_ms", "st");
    }

    int failures = 0;
    Mpz mp_p, mp_q, mp_N;
    for (int bits = min_bits; bits <= max_bits; bits += step) {
        for (int s = 0; s < seeds; ++s) {
            make_semiprime_mpz(mp_p, mp_q, mp_N, bits, s, safe_primes);
            int actual_bits = (int)mpz_sizeinbase(mp_N, 2);
            auto r = factor_gnfs_native(mp_N, deg, BR, BA, I_ov, J_ov, threads, max_wall_s);
            bool ok = verify_gnfs_res(mp_N, mp_p, mp_q, r);
            if (!ok) ++failures;
            if (json_out) {
                print_json(mp_N, mp_p, mp_q, actual_bits, s, safe_primes, r);
            } else {
                std::printf("%4d | %4d | %3d | %4llu | %6zu | %6zu | %5zu | %6.1f | %7zu | %7.1f | %8.1f | %7.1f | %7.1f | %7.1f | %9.1f | %s\n",
                            actual_bits, s, r.degree, (unsigned long long)r.a_d, r.base_cols, r.sge_cols, r.special_qs,
                            (double)r.cands / 1e6, r.surviving_rels,
                            r.t_poly * 1e3, r.t_sieve * 1e3, r.t_cof * 1e3, r.t_la * 1e3,
                            r.t_sqrt * 1e3, r.t_total * 1e3, ok ? "OK" : "FAIL");
                std::fflush(stdout);
            }
        }
    }
    return failures == 0 ? 0 : 1;
}
