#include "common/factor_common.hpp"
#include "common/mont128.hpp"
#include "common/qform.hpp"
#include "common/u256_mont.hpp"

#include <algorithm>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <string>
#include <utility>
#include <vector>

using namespace open3;

namespace {

// =============================================================================
// 1. Compact Open-Addressing Hash Table for Negation-Symmetric Baby Steps
//    Key = (a, |b|) (16 bytes; c is uniquely determined by Delta = b^2 - 4ac!).
//    Empty sentinel: a == 0 (all reduced positive-definite forms have a >= 1).
// =============================================================================

struct BabyEntry {
    u64 a = 0;
    u64 abs_b = 0;
    u32 val = 0; // (j << 1) | (b >= 0 ? 1 : 0)
};

struct FlatBabyTable {
    std::vector<BabyEntry> slots;
    size_t mask = 0;

    void init(size_t expected_items) {
        size_t cap = 64;
        while (cap < expected_items * 2 + 16) cap <<= 1;
        slots.assign(cap, BabyEntry{});
        mask = cap - 1;
    }

    static inline size_t hash_key(u64 a, u64 ab) {
        u64 h = a * 0x9e3779b97f4a7c15ULL;
        h ^= (ab + 0xbf58476d1ce4e5b9ULL) + (h << 6) + (h >> 2);
        h ^= h >> 30;
        h *= 0xbf58476d1ce4e5b9ULL;
        h ^= h >> 27;
        return (size_t)h;
    }

    inline void insert_if_absent(u64 a, u64 ab, u32 j, bool b_nonneg) {
        size_t idx = hash_key(a, ab) & mask;
        while (true) {
            BabyEntry& e = slots[idx];
            if (e.a == 0) {
                e.a = a;
                e.abs_b = ab;
                e.val = (j << 1) | (b_nonneg ? 1U : 0U);
                return;
            }
            if (e.a == a && e.abs_b == ab) return;
            idx = (idx + 1) & mask;
        }
    }

    inline bool find(u64 a, u64 ab, u32& j_out, bool& b_nonneg_out) const {
        size_t idx = hash_key(a, ab) & mask;
        while (true) {
            const BabyEntry& e = slots[idx];
            if (e.a == 0) return false;
            if (e.a == a && e.abs_b == ab) {
                j_out = e.val >> 1;
                b_nonneg_out = (e.val & 1U) != 0;
                return true;
            }
            idx = (idx + 1) & mask;
        }
    }
};

// =============================================================================
// 2. Stage-1 Odd Prime-Power Chunk Builder (lcm_odd(1..D), zero bigint!)
// =============================================================================

std::vector<u64> build_stage1_odd_chunks(u32 D, u64& total_bits_out) {
    auto primes = primes_up_to(D);
    std::vector<u64> chunks;
    u64 cur = 1;
    total_bits_out = 0;
    constexpr u64 LIM = 1ULL << 62;

    for (u32 q : primes) {
        if (q == 2) continue;
        u64 pe = q;
        while (pe * (u64)q <= (u64)D) pe *= (u64)q;
        if (cur > LIM / pe) {
            total_bits_out += (u64)bit_length_u64(cur);
            chunks.push_back(cur);
            cur = pe;
        } else {
            cur *= pe;
        }
    }
    if (cur > 1) {
        total_bits_out += (u64)bit_length_u64(cur);
        chunks.push_back(cur);
    }
    return chunks;
}

std::vector<QForm128> find_prime_forms_128(const QForm128Ctx& ctx, u128 kN, int count = 4) {
    static constexpr u32 small_primes[] = {
        3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71,
        73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127
    };
    std::vector<QForm128> forms;
    forms.reserve((size_t)count);
    for (u32 ell : small_primes) {
        u64 rem = (u64)(kN % ell);
        if (rem == 0) continue;
        u64 neg_rem = ell - rem;
        i64 r = tonelli_shanks_u64(neg_rem, ell);
        if (r < 0) continue;
        i64 b0 = (2 * r) % (2 * (i64)ell);
        if (b0 > (i64)ell) b0 -= 2 * (i64)ell;
        u128 abs_b = (b0 < 0) ? (u128)(-b0) : (u128)b0;
        u128 c0 = ((abs_b * abs_b + ctx.absD) >> 2) / ell;
        QForm128 f = ctx.reduce(ell, b0, c0);
        if (f.a > 1) {
            forms.push_back(f);
            if ((int)forms.size() >= count) break;
        }
    }
    return forms;
}

// =============================================================================
// 3. Native Algorithm B: Cl(-4*k*N) Stage-1 P_D + Flat Hash-Table BSGS
// =============================================================================

struct AlgBResult {
    u128 p = 0;
    u128 q = 0;
    u32 D = 0;
    u32 B_last = 0;
    int k_tried = 0;
    u32 k_hit = 0;
    u64 ops_stage1 = 0;
    u64 ops_bsgs = 0;
    double t_stage1 = 0.0;
    double t_bsgs = 0.0;
    double t_total = 0.0;
    std::string stage;
};

AlgBResult factor_cl_stage1_bsgs(
    u128 N,
    int max_k = 40,
    double D_scale = 1.0,
    double B_scale = 1.0
) {
    double t0 = now_sec();
    AlgBResult res;

    if ((N & 1) == 0) {
        res.p = 2; res.q = N / 2; res.stage = "even"; res.t_total = now_sec() - t0;
        return res;
    }

    double N_d = (double)N;
    u32 D = (u32)std::max(11.0, std::round(D_scale * std::pow(N_d, 1.0 / 6.0)));
    res.D = D;

    // Free small-prime trial check up to min(D, 2000)
    auto small_p = primes_up_to(std::min<u32>(D, 2000));
    for (u32 pr : small_p) {
        if (N % pr == 0 && (u128)pr < N) {
            res.p = std::min<u128>(pr, N / pr);
            res.q = std::max<u128>(pr, N / pr);
            res.stage = "small_prime";
            res.t_total = now_sec() - t0;
            return res;
        }
    }

    u64 stage1_bits = 0;
    auto stage1_chunks = build_stage1_odd_chunks(D, stage1_bits);
    (void)stage1_bits;

    double lnN = (double)bit_length_u128(N) * std::log(2.0);
    double lnlnN = std::max(2.0, std::log(std::max(2.0, lnN)));
    double sqrtN = std::sqrt(N_d);

    FlatBabyTable baby;

    for (u32 k = 1; k <= (u32)max_k; ++k) {
        if (!is_squarefree_u32(k)) continue;
        u128 gk = gcd_u128(k, N);
        if (gk > 1 && gk < N) {
            res.p = std::min(gk, N / gk);
            res.q = std::max(gk, N / gk);
            res.k_hit = k;
            res.stage = "gcd_k";
            res.t_total = now_sec() - t0;
            return res;
        }
        if (gk > 1) continue;

        ++res.k_tried;
        u128 kN = (u128)k * N;
        u128 absD = kN << 2; // |Delta| = 4*k*N
        QForm128Ctx ctx(absD);

        auto pforms = find_prime_forms_128(ctx, kN, 4);
        if (pforms.empty()) continue;

        // Bound on h(-4*k*N): ~1.1 * sqrt(k*N) * ln(ln(N)) => B = sqrt(h_est / (2*D))
        double h_est = 1.1 * std::sqrt((double)k) * sqrtN * lnlnN;
        u32 B = (u32)std::max(6.0, std::ceil(B_scale * std::sqrt(h_est / (2.0 * (double)D) + 2.0)) + 2.0);
        res.B_last = B;

        auto peel_2_power = [&](QForm128 start, u64& ops_ctr) -> u128 {
            QForm128 cur = start;
            for (int iter = 0; iter < 40; ++iter) {
                if (cur == ctx.ident) return 0;
                QForm128 nxt = ctx.square(cur);
                ++ops_ctr;
                if (nxt == ctx.ident) {
                    return QForm128Ctx::try_split_ambiguous(cur, N);
                }
                cur = nxt;
            }
            return 0;
        };

        auto pow_stage1 = [&](QForm128 f, u64& ops_ctr) -> QForm128 {
            for (u64 chunk : stage1_chunks) {
                f = ctx.pow_u64(f, chunk, &ops_ctr);
            }
            return f;
        };

        // Stage 1 on f0
        double ts1 = now_sec();
        QForm128 g_form = pow_stage1(pforms[0], res.ops_stage1);
        res.t_stage1 += now_sec() - ts1;

        u128 fac = peel_2_power(g_form, res.ops_stage1);
        if (fac > 1 && fac < N) {
            res.p = std::min(fac, N / fac);
            res.q = std::max(fac, N / fac);
            res.k_hit = k;
            res.stage = "stage1";
            res.t_total = now_sec() - t0;
            return res;
        }

        // Stage 2: Negation-Symmetric Flat Hash-Table BSGS
        double tbs0 = now_sec();
        baby.init(B + 1);
        QForm128 cur = ctx.ident;
        for (u32 j = 0; j <= B; ++j) {
            u64 ab = (cur.b < 0) ? (u64)(-cur.b) : (u64)cur.b;
            baby.insert_if_absent((u64)cur.a, ab, j, cur.b >= 0);
            if (j < B) {
                cur = ctx.compose(cur, g_form);
                ++res.ops_bsgs;
            }
        }
        // cur == g_form^B => stride = g_form^(2*B) in 1 single NUDUPL!
        QForm128 stride = ctx.square(cur);
        ++res.ops_bsgs;

        QForm128 cur_g = stride;
        u64 hit_M = 0;
        for (u32 step = 1; step <= B; ++step) {
            u64 ab = (cur_g.b < 0) ? (u64)(-cur_g.b) : (u64)cur_g.b;
            u32 j_hit = 0;
            bool b_nonneg = false;
            if (baby.find((u64)cur_g.a, ab, j_hit, b_nonneg)) {
                bool g_nonneg = (cur_g.b >= 0);
                if (cur_g.b == 0 || g_nonneg == b_nonneg) {
                    hit_M = 2ULL * (u64)step * (u64)B - (u64)j_hit;
                } else {
                    hit_M = 2ULL * (u64)step * (u64)B + (u64)j_hit;
                }
                break;
            }
            if (step < B) {
                cur_g = ctx.compose(cur_g, stride);
                ++res.ops_bsgs;
            }
        }
        res.t_bsgs += now_sec() - tbs0;

        if (hit_M > 0) {
            u64 M_odd = hit_M >> __builtin_ctzll(hit_M);
            QForm128 h0 = ctx.pow_u64(g_form, M_odd, &res.ops_bsgs);
            fac = peel_2_power(h0, res.ops_bsgs);
            if (fac > 1 && fac < N) {
                res.p = std::min(fac, N / fac);
                res.q = std::max(fac, N / fac);
                res.k_hit = k;
                res.stage = "bsgs_f0";
                res.t_total = now_sec() - t0;
                return res;
            }
            // Try remaining deterministic prime forms on the SAME hitting k (zero extra BSGS!)
            for (size_t fi = 1; fi < pforms.size(); ++fi) {
                double ts_alt = now_sec();
                QForm128 g_alt = pow_stage1(pforms[fi], res.ops_stage1);
                res.t_stage1 += now_sec() - ts_alt;
                QForm128 h_alt = ctx.pow_u64(g_alt, M_odd, &res.ops_bsgs);
                fac = peel_2_power(h_alt, res.ops_bsgs);
                if (fac > 1 && fac < N) {
                    res.p = std::min(fac, N / fac);
                    res.q = std::max(fac, N / fac);
                    res.k_hit = k;
                    res.stage = "bsgs_falt";
                    res.t_total = now_sec() - t0;
                    return res;
                }
            }
        }
    }

    res.stage = "not_found";
    res.t_total = now_sec() - t0;
    return res;
}

std::pair<u64, u64> make_safe_semiprime_u64(int bits, int seed_idx) {
    int half = bits / 2;
    int other = bits - half;
    double c1 = 1.37 + 0.017 * seed_idx;
    double c2 = 1.73 + 0.023 * seed_idx;
    u64 ps = (u64)std::llround(c1 * std::ldexp(1.0, half - 1));
    u64 qs = (u64)std::llround(c2 * std::ldexp(1.0, other - 1));
    u64 p = next_safe_prime_u64(ps);
    u64 q = next_safe_prime_u64(qs);
    while (p == q) q = next_safe_prime_u64(q + 2);
    return {std::min(p, q), std::max(p, q)};
}

} // namespace

int main(int argc, char** argv) {
    std::string single_N;
    int min_bits = 64, max_bits = 112, step = 8, seeds = 3;
    int max_k = 40;
    double D_scale = 1.0, B_scale = 1.0;
    bool json_out = false;

    for (int i = 1; i < argc; ++i) {
        std::string a = argv[i];
        if (a == "--single" && i + 1 < argc) single_N = argv[++i];
        else if (a == "--min-bits" && i + 1 < argc) min_bits = std::atoi(argv[++i]);
        else if (a == "--max-bits" && i + 1 < argc) max_bits = std::atoi(argv[++i]);
        else if (a == "--step" && i + 1 < argc) step = std::atoi(argv[++i]);
        else if (a == "--seeds" && i + 1 < argc) seeds = std::atoi(argv[++i]);
        else if (a == "--max-k" && i + 1 < argc) max_k = std::atoi(argv[++i]);
        else if (a == "--D-scale" && i + 1 < argc) D_scale = std::atof(argv[++i]);
        else if (a == "--B-scale" && i + 1 < argc) B_scale = std::atof(argv[++i]);
        else if (a == "--json") json_out = true;
    }

    if (!single_N.empty()) {
        u128 N = str_to_u128(single_N.c_str());
        auto r = factor_cl_stage1_bsgs(N, max_k, D_scale, B_scale);
        bool ok = (r.p > 1 && r.q > 1 && r.p * r.q == N);
        if (json_out) {
            std::printf(
                "{\"bits\":%d,\"N\":\"%s\",\"ok\":%s,\"p\":\"%s\",\"q\":\"%s\","
                "\"D\":%u,\"B\":%u,\"k_tried\":%d,\"k_hit\":%u,\"ops_s1\":%llu,\"ops_bsgs\":%llu,"
                "\"t_s1_ms\":%.3f,\"t_bsgs_ms\":%.3f,\"t_total_ms\":%.3f,\"stage\":\"%s\"}\n",
                bit_length_u128(N), u128_to_str(N).c_str(), ok ? "true" : "false",
                u128_to_str(r.p).c_str(), u128_to_str(r.q).c_str(),
                r.D, r.B_last, r.k_tried, r.k_hit,
                (unsigned long long)r.ops_stage1, (unsigned long long)r.ops_bsgs,
                r.t_stage1 * 1e3, r.t_bsgs * 1e3, r.t_total * 1e3, r.stage.c_str()
            );
        } else {
            std::printf("N (%db) = %s * %s | D=%u B=%u k=%d(hit=%u) ops=%llu+%llu s1=%.2fms bsgs=%.2fms TOTAL=%.2fms [%s:%s]\n",
                        bit_length_u128(N), u128_to_str(r.p).c_str(), u128_to_str(r.q).c_str(),
                        r.D, r.B_last, r.k_tried, r.k_hit,
                        (unsigned long long)r.ops_stage1, (unsigned long long)r.ops_bsgs,
                        r.t_stage1 * 1e3, r.t_bsgs * 1e3, r.t_total * 1e3,
                        r.stage.c_str(), ok ? "OK" : "FAIL");
        }
        return ok ? 0 : 1;
    }

    if (!json_out) {
        std::printf("%4s | %4s | %7s | %7s | %4s | %4s | %9s | %9s | %9s | %9s | %9s | %s\n",
                    "bits", "seed", "D", "B", "kTry", "kHit", "ops_s1", "ops_bsgs",
                    "s1_ms", "bsgs_ms", "total_ms", "stage");
    }

    int failures = 0;
    for (int bits = min_bits; bits <= max_bits; bits += step) {
        for (int s = 0; s < seeds; ++s) {
            auto [p, q] = make_safe_semiprime_u64(bits, s);
            u128 N = (u128)p * (u128)q;
            int actual_bits = bit_length_u128(N);
            auto r = factor_cl_stage1_bsgs(N, max_k, D_scale, B_scale);
            bool ok = (r.p == p && r.q == q && r.p * r.q == N);
            if (!ok) ++failures;
            if (json_out) {
                std::printf(
                    "{\"bits\":%d,\"seed\":%d,\"N\":\"%s\",\"p\":\"%llu\",\"q\":\"%llu\","
                    "\"ok\":%s,\"D\":%u,\"B\":%u,\"k_tried\":%d,\"k_hit\":%u,"
                    "\"ops_s1\":%llu,\"ops_bsgs\":%llu,\"t_s1_ms\":%.3f,\"t_bsgs_ms\":%.3f,"
                    "\"t_total_ms\":%.3f,\"stage\":\"%s\"}\n",
                    actual_bits, s, u128_to_str(N).c_str(),
                    (unsigned long long)p, (unsigned long long)q,
                    ok ? "true" : "false", r.D, r.B_last, r.k_tried, r.k_hit,
                    (unsigned long long)r.ops_stage1, (unsigned long long)r.ops_bsgs,
                    r.t_stage1 * 1e3, r.t_bsgs * 1e3, r.t_total * 1e3, r.stage.c_str()
                );
            } else {
                std::printf("%4d | %4d | %7u | %7u | %4d | %4u | %9llu | %9llu | %9.2f | %9.2f | %9.2f | %s (%s)\n",
                            actual_bits, s, r.D, r.B_last, r.k_tried, r.k_hit,
                            (unsigned long long)r.ops_stage1, (unsigned long long)r.ops_bsgs,
                            r.t_stage1 * 1e3, r.t_bsgs * 1e3, r.t_total * 1e3,
                            r.stage.c_str(), ok ? "OK" : "FAIL");
            }
            std::fflush(stdout);
        }
    }
    return failures == 0 ? 0 : 1;
}
