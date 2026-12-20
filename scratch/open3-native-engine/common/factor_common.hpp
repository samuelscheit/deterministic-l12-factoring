#pragma once

#include "mont128.hpp"

#include <algorithm>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <optional>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>

namespace open3 {

inline double now_sec() {
    using clock = std::chrono::steady_clock;
    static const auto t0 = clock::now();
    return std::chrono::duration<double>(clock::now() - t0).count();
}

// =============================================================================
// 1. Deterministic Sieves & Modular Square Roots (Tonelli-Shanks + Hensel)
// =============================================================================

inline std::vector<u32> sieve_spf(u32 limit) {
    std::vector<u32> spf(limit + 1);
    for (u32 i = 0; i <= limit; ++i) spf[i] = i;
    for (u32 i = 2; (u64)i * i <= limit; ++i) {
        if (spf[i] == i) {
            for (u32 j = i * i; j <= limit; j += i) {
                if (spf[j] == j) spf[j] = i;
            }
        }
    }
    return spf;
}

inline std::vector<u32> primes_up_to(u32 B) {
    if (B < 2) return {};
    std::vector<u8> is_p(B + 1, 1);
    is_p[0] = is_p[1] = 0;
    for (u32 i = 2; (u64)i * i <= B; ++i) {
        if (is_p[i]) {
            for (u32 j = i * i; j <= B; j += i) is_p[j] = 0;
        }
    }
    std::vector<u32> primes;
    primes.reserve(B / std::max(2, (int)std::log(std::max<u32>(B, 4))) + 16);
    for (u32 i = 2; i <= B; ++i) {
        if (is_p[i]) primes.push_back(i);
    }
    return primes;
}

inline int legendre_u64(u64 a, u64 p) {
    a %= p;
    if (a == 0) return 0;
    u64 r = powmod_u64(a, (p - 1) >> 1, p);
    return (r == p - 1) ? -1 : (int)r;
}

// Returns -1 if QNR, else square root r in [0, p-1] with r^2 == a (mod p).
inline i64 tonelli_shanks_u64(u64 n, u64 p) {
    n %= p;
    if (n == 0) return 0;
    if (p == 2) return (i64)n;
    if (powmod_u64(n, (p - 1) >> 1, p) != 1) return -1;
    if ((p & 3) == 3) return (i64)powmod_u64(n, (p + 1) >> 2, p);
    u64 q = p - 1;
    int s = __builtin_ctzll(q);
    q >>= s;
    u64 z = 2;
    while (powmod_u64(z, (p - 1) >> 1, p) != p - 1) ++z;
    int m = s;
    u64 c = powmod_u64(z, q, p);
    u64 t = powmod_u64(n, q, p);
    u64 r = powmod_u64(n, (q + 1) >> 1, p);
    while (t != 1) {
        int i = 1;
        u64 tmp = mulmod_u64(t, t, p);
        while (tmp != 1) {
            tmp = mulmod_u64(tmp, tmp, p);
            ++i;
        }
        u64 b = powmod_u64(c, 1ULL << (m - i - 1), p);
        m = i;
        c = mulmod_u64(b, b, p);
        t = mulmod_u64(t, c, p);
        r = mulmod_u64(r, b, p);
    }
    return (i64)r;
}

// Compute square root of signed a mod p^k (odd prime p, gcd(a, p) = 1, p^k < 2^62).
// Returns std::nullopt if QNR or divisible by p.
inline std::optional<u64> sqrt_mod_prime_power(i128 a_signed, u64 p, int k) {
    u64 pk = 1;
    for (int i = 0; i < k; ++i) pk *= p;
    u64 a_mod = mod_i128_u64(a_signed, pk);
    i64 r0 = tonelli_shanks_u64(a_mod % p, p);
    if (r0 <= 0) return std::nullopt;
    u64 r = (u64)r0;
    u64 cur_mod = p;
    while (cur_mod < pk) {
        u128 next_w = (u128)cur_mod * cur_mod;
        u64 next_mod = (next_w > pk) ? pk : (u64)next_w;
        u64 a_cur = a_mod % next_mod;
        u64 r2 = (u64)(((u128)r * r) % next_mod);
        u64 diff = (a_cur >= r2) ? (a_cur - r2) : (a_cur + next_mod - r2);
        u64 inv2r = modinv_u64((2 * r) % next_mod, next_mod);
        r = (u64)((r + (u128)diff * inv2r) % next_mod);
        cur_mod = next_mod;
    }
    return r;
}

// Fast Door C Hensel lift: square root of a (mod p^2) for odd prime p, p^2 < 2^64.
// Note: supports a_mod_p2 = a % p^2 directly so a can be > 128 bits!
inline std::optional<u64> sqrt_mod_p2_from_rem(u64 a_mod_p2, u64 p) {
    i64 r1_s = tonelli_shanks_u64(a_mod_p2 % p, p);
    if (r1_s <= 0) return std::nullopt;
    u64 r1 = (u64)r1_s;
    u64 p2 = p * p;
    u64 r1_sq = r1 * r1;
    u64 diff_full = (a_mod_p2 >= r1_sq) ? (a_mod_p2 - r1_sq) : (a_mod_p2 + p2 - r1_sq);
    u64 diff = diff_full / p;
    u64 inv2r = modinv_u64((2 * r1) % p, p);
    u64 k = mulmod_u64(diff, inv2r, p);
    u64 r = (r1 + p * k) % p2;
    return r;
}

// =============================================================================
// 2. Deterministic Knuth-Schroeppel Multiplier & QR Factor Base
// =============================================================================

inline bool is_squarefree_u32(u32 n) {
    for (u32 d = 2; d * d <= n; ++d) {
        if (n % (d * d) == 0) return false;
    }
    return true;
}

// Returns {best_k, direct_factor_or_0}.
inline std::pair<u64, u128> choose_knuth_schroeppel(
    u128 N,
    bool require_1mod8 = false,
    u32 max_k = 97,
    u32 score_bound = 100
) {
    auto small_p = primes_up_to(score_bound);
    u64 best_k = 1;
    double best_score = -1e18;

    for (u32 k = 1; k <= max_k; ++k) {
        if (!is_squarefree_u32(k)) continue;
        u128 g = gcd_u128(k, N);
        if (g > 1 && g < N) return {k, g};
        u32 mod8 = (u32)((k * (u32)(N & 7)) & 7);
        if (require_1mod8 && mod8 != 1) continue;

        double score = -0.5 * std::log((double)k);
        if (mod8 == 1) score += 2.0 * std::log(2.0);
        else if (mod8 == 5) score += 1.0 * std::log(2.0);
        else score += 0.5 * std::log(2.0);

        for (u32 p : small_p) {
            if (p == 2) continue;
            u64 kN_mod_p = ((u64)(N % p) * (k % p)) % p;
            if (kN_mod_p == 0) {
                score += std::log((double)p) / (double)p;
            } else if (legendre_u64(kN_mod_p, p) == 1) {
                score += (2.0 * std::log((double)p)) / (double)p;
            }
        }
        if (score > best_score) {
            best_score = score;
            best_k = k;
        }
    }
    return {best_k, 0};
}

struct FactorBase {
    u64 k = 1;
    u32 B = 0;
    std::vector<u32> odd_primes;
    std::vector<u32> roots; // r_i = sqrt(k*N) mod odd_primes[i] (0 if p | k)
    u128 direct_factor = 0;
};

inline FactorBase build_factor_base(u128 N, u64 k, u32 B) {
    FactorBase fb;
    fb.k = k;
    fb.B = B;
    auto all_p = primes_up_to(B);
    fb.odd_primes.reserve(all_p.size() / 2 + 16);
    fb.roots.reserve(all_p.size() / 2 + 16);
    for (u32 p : all_p) {
        if (p == 2) continue;
        u64 n_mod = (u64)(N % p);
        if (n_mod == 0) {
            fb.direct_factor = p;
            return fb;
        }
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

// =============================================================================
// 3. Deterministic 64-bit Mont64 Brent-Pollard-Rho 2LP Cofactor Splitter
//    (Zero RNG, Zero division inside inner loop! ~0.5-1.5 us per 40-bit split!)
// =============================================================================

inline u64 det_brent_rho_mont64(u64 n, u32 max_steps = 8192) {
    if ((n & 1) == 0) return 2;
    Mont64 mont(n);
    const u64 x0_m = mont.to_mont(2);

    for (u64 c_std = 1; c_std <= 16; ++c_std) {
        const u64 c_m = mont.to_mont(c_std);
        u64 y = x0_m, x = x0_m, ys = x0_m;
        u64 q = mont.r_mod;
        u64 r = 1;
        u64 g = 1;
        u32 steps = 0;
        constexpr u64 M_BATCH = 64;

        auto f = [&](u64 v) -> u64 { return mont.add(mont.mul(v, v), c_m); };

        while (g == 1 && steps < max_steps) {
            x = y;
            for (u64 i = 0; i < r; ++i) y = f(y);
            u64 k = 0;
            while (k < r && g == 1 && steps < max_steps) {
                ys = y;
                u64 lim = std::min(M_BATCH, r - k);
                for (u64 i = 0; i < lim; ++i) {
                    y = f(y);
                    u64 diff = x > y ? (x - y) : (y - x);
                    q = mont.mul(q, diff);
                }
                // Note: gcd(q_mont, n) == gcd(q_std, n) because gcd(2^64, n) == 1!
                g = gcd_u64(q, n);
                k += M_BATCH;
                steps += (u32)lim;
            }
            r <<= 1;
        }
        if (g == n) {
            do {
                ys = f(ys);
                u64 diff = x > ys ? (x - ys) : (ys - x);
                g = gcd_u64(diff, n);
            } while (g == 1);
        }
        if (g > 1 && g < n) return g;
        if (steps >= max_steps) return 0; // factor > expected 2LP bound
    }
    return 0;
}

// Deterministically split composite 64-bit cofactor n = L1 * L2 (n odd, composite)
// Optional max_steps cap avoids wasting cycles on cofactors whose factors exceed L_max.
inline u64 split_composite_u64(u64 n, u32 max_steps = 8192) {
    if ((n & 1) == 0) return 2;
    // Fast perfect-square check
    u64 r = (u64)std::sqrt((double)n);
    while ((u128)(r + 1) * (r + 1) <= n) ++r;
    while ((u128)r * r > n) --r;
    if ((u128)r * r == n) return r;
    return det_brent_rho_mont64(n, max_steps);
}

// =============================================================================
// 4. Deterministic 1LP + 2LP Relation Store (Spanning-Forest Cycle Combiner)
//    + Word-Packed GF(2) Gaussian Elimination
// =============================================================================

struct SparseRel {
    u128 x_mod;
    u8 sign_bit;
    u16 exp2;
    std::vector<std::pair<u16, u16>> exps; // sorted by fb_idx
};

inline void add_sparse_exps(
    std::vector<std::pair<u16, u16>>& dst,
    const std::vector<std::pair<u16, u16>>& src
) {
    if (src.empty()) return;
    if (dst.empty()) { dst = src; return; }
    std::vector<std::pair<u16, u16>> merged;
    merged.reserve(dst.size() + src.size());
    size_t i = 0, j = 0;
    while (i < dst.size() && j < src.size()) {
        if (dst[i].first < src[j].first) {
            merged.push_back(dst[i++]);
        } else if (dst[i].first > src[j].first) {
            merged.push_back(src[j++]);
        } else {
            merged.push_back({dst[i].first, (u16)(dst[i].second + src[j].second)});
            ++i; ++j;
        }
    }
    while (i < dst.size()) merged.push_back(dst[i++]);
    while (j < src.size()) merged.push_back(src[j++]);
    dst.swap(merged);
}

struct RelationStore {
    u128 N;
    Mont128 mont;
    const std::vector<u32>& odd_primes;
    u64 lp_bound;
    u64 lp2_bound;
    bool allow_2lp;
    size_t n_cols; // 2 + odd_primes.size()

    std::vector<SparseRel> fulls;
    u128 direct_factor = 0;

    // Telemetry
    size_t n_direct_fulls = 0;
    size_t n_1lp_partials = 0;
    size_t n_2lp_partials = 0;
    size_t n_lp_combined = 0;

    // Deduplicate x_mod via canonical min(x_mod, N - x_mod)
    struct U128Hash {
        size_t operator()(u128 x) const noexcept {
            u64 lo = (u64)x;
            u64 hi = (u64)(x >> 64);
            lo ^= hi + 0x9e3779b97f4a7c15ULL + (lo << 6) + (lo >> 2);
            return (size_t)lo;
        }
    };
    std::unordered_set<u128, U128Hash> seen_x;

    // Spanning forest for 1LP + 2LP cycle finding:
    // Vertex 1 is the special "full" anchor; large primes L > 1 are vertices.
    // Every vertex present in the forest has an entry in `nodes`:
    //   parent == 0 means root of its component tree.
    //   edge_rel_idx is the index into `partial_rels` for the edge (v, parent).
    struct ForestNode {
        u64 parent = 0;       // 0 if root
        u32 edge_rel_idx = 0; // relation connecting this node to parent
        u32 comp_size = 1;    // valid at root
    };
    std::unordered_map<u64, ForestNode> forest;
    std::vector<SparseRel> partial_rels;

    RelationStore(
        u128 modN,
        const std::vector<u32>& primes,
        u64 lp1,
        u64 lp2 = 0,
        bool use_2lp = true
    )
        : N(modN),
          mont(modN),
          odd_primes(primes),
          lp_bound(lp1),
          lp2_bound(lp2),
          allow_2lp(use_2lp && lp2 > lp1),
          n_cols(2 + primes.size()) {
        forest[1] = ForestNode{0, 0, 1};
    }

    // Factor already-verified smooth part over {2} U odd_primes
    bool factor_smooth_part(u128 val, u16& exp2_out, std::vector<std::pair<u16, u16>>& exps_out) const {
        exps_out.clear();
        if (val == 0) return false;
        int tz = ctz_u128(val);
        exp2_out = (u16)tz;
        u128 rem = val >> tz;
        if (rem == 1) return true;
        const size_t K = odd_primes.size();
        for (size_t idx = 0; idx < K; ++idx) {
            u32 p = odd_primes[idx];
            if ((u128)p * p > rem) break;
            if (rem % p == 0) {
                u16 e = 0;
                do {
                    rem /= p;
                    ++e;
                } while (rem % p == 0);
                exps_out.push_back({(u16)idx, e});
                if (rem == 1) return true;
            }
        }
        if (rem > 1) {
            if (rem > odd_primes.back()) return false;
            u32 r32 = (u32)rem;
            auto it = std::lower_bound(odd_primes.begin(), odd_primes.end(), r32);
            if (it != odd_primes.end() && *it == r32) {
                exps_out.push_back({(u16)(it - odd_primes.begin()), 1});
                return true;
            }
            return false;
        }
        return true;
    }

    // Helper: walk path from v to root, returning [v, parent(v), ..., root]
    std::vector<u64> path_to_root(u64 v) const {
        std::vector<u64> path;
        u64 cur = v;
        while (cur != 0) {
            path.push_back(cur);
            auto it = forest.find(cur);
            if (it == forest.end()) break;
            cur = it->second.parent;
        }
        return path;
    }

    // Re-root the component containing v so that v becomes the new root
    void reroot(u64 v) {
        auto path = path_to_root(v);
        if (path.size() <= 1) return;
        u64 old_root = path.back();
        u32 total_sz = forest[old_root].comp_size;
        // Reverse edges along path[0] -> path[1] -> ... -> old_root
        // Save edge indices along path before mutating
        std::vector<u32> edges(path.size() - 1);
        for (size_t i = 0; i + 1 < path.size(); ++i) {
            edges[i] = forest[path[i]].edge_rel_idx;
        }
        forest[v].parent = 0;
        forest[v].edge_rel_idx = 0;
        forest[v].comp_size = total_sz;
        for (size_t i = 0; i + 1 < path.size(); ++i) {
            forest[path[i + 1]].parent = path[i];
            forest[path[i + 1]].edge_rel_idx = edges[i];
        }
    }

    // Add a fully-factored relation with 0, 1, or 2 large primes (L1, L2)
    // Invariant: x_mod^2 === (-1)^sign_bit * 2^exp2 * prod(p_i^e_i) * L1 * L2 (mod N)
    bool add_factored_relation(
        u128 x_mod,
        u8 sign_bit,
        u16 exp2,
        std::vector<std::pair<u16, u16>>&& exps,
        u64 L1,
        u64 L2
    ) {
        if (direct_factor != 0) return true;
        x_mod %= N;
        if (x_mod == 0) return false;
        u128 x_canon = std::min(x_mod, N - x_mod);
        if (!seen_x.insert(x_canon).second) return false;

        // Equal large primes: (x * L1^-1)^2 === smooth_part (mod N)!
        if (L1 > 1 && L1 == L2) {
            auto [invL, g] = modinv_u128_checked(L1, N);
            if (g > 1 && g < N) { direct_factor = g; return true; }
            if (g != 1) return false;
            u128 nx = mont.from_mont(mont.mul(mont.to_mont(x_mod), mont.to_mont(invL)));
            fulls.push_back(SparseRel{nx, sign_bit, exp2, std::move(exps)});
            ++n_direct_fulls;
            return true;
        }

        // Direct full relation
        if (L1 == 1 && L2 == 1) {
            fulls.push_back(SparseRel{x_mod, sign_bit, exp2, std::move(exps)});
            ++n_direct_fulls;
            return true;
        }

        // Canonical edge (u, v) in large-prime graph (u < v, u=1 for 1LP)
        u64 u = std::min(L1, L2);
        u64 v = std::max(L1, L2);
        if (u == 1) ++n_1lp_partials;
        else ++n_2lp_partials;

        if (forest.find(u) == forest.end()) forest[u] = ForestNode{0, 0, 1};
        if (forest.find(v) == forest.end()) forest[v] = ForestNode{0, 0, 1};

        auto path_u = path_to_root(u);
        auto path_v = path_to_root(v);
        u64 root_u = path_u.back();
        u64 root_v = path_v.back();

        if (root_u != root_v) {
            // Merge smaller component into larger component (prefer keeping vertex 1 as root)
            u32 sz_u = forest[root_u].comp_size;
            u32 sz_v = forest[root_v].comp_size;
            u32 rel_idx = (u32)partial_rels.size();
            partial_rels.push_back(SparseRel{x_mod, sign_bit, exp2, std::move(exps)});

            if (root_v == 1 || (root_u != 1 && sz_u < sz_v)) {
                // Re-root u's component at u and attach u -> v
                reroot(u);
                forest[u].parent = v;
                forest[u].edge_rel_idx = rel_idx;
                forest[root_v].comp_size = sz_u + sz_v;
            } else {
                // Re-root v's component at v and attach v -> u
                reroot(v);
                forest[v].parent = u;
                forest[v].edge_rel_idx = rel_idx;
                forest[root_u].comp_size = sz_u + sz_v;
            }
            return false;
        }

        // Same component => fundamental cycle formed!
        // Strip common suffix above LCA
        size_t iu = path_u.size();
        size_t iv = path_v.size();
        while (iu > 1 && iv > 1 && path_u[iu - 2] == path_v[iv - 2]) {
            --iu;
            --iv;
        }
        // Vertices on cycle: path_u[0 .. iu-1] (ending at LCA = path_u[iu-1])
        // and path_v[0 .. iv-2] (below LCA).
        // Edges on cycle:
        //   new edge (u, v)
        //   tree edges (path_u[k], path_u[k+1]) for k = 0 .. iu-2
        //   tree edges (path_v[k], path_v[k+1]) for k = 0 .. iv-2
        const size_t cycle_len = 1 + (iu - 1) + (iv - 1);
        if (cycle_len > 32) return false; // keep sparse

        u128 prod_x = mont.to_mont(x_mod);
        u8 comb_sign = sign_bit;
        u16 comb_exp2 = exp2;
        std::vector<std::pair<u16, u16>> comb_exps = std::move(exps);

        auto absorb_edge = [&](u32 ridx) {
            const auto& r = partial_rels[ridx];
            prod_x = mont.mul(prod_x, mont.to_mont(r.x_mod));
            comb_sign ^= r.sign_bit;
            comb_exp2 = (u16)(comb_exp2 + r.exp2);
            add_sparse_exps(comb_exps, r.exps);
        };

        for (size_t k = 0; k + 1 < iu; ++k) absorb_edge(forest[path_u[k]].edge_rel_idx);
        for (size_t k = 0; k + 1 < iv; ++k) absorb_edge(forest[path_v[k]].edge_rel_idx);

        // Divide prod_x by every large prime vertex (> 1) on the cycle once!
        u128 denom = mont.r_mod;
        auto absorb_lp = [&](u64 lp) -> bool {
            if (lp <= 1) return true;
            u128 g = gcd_u128(lp, N);
            if (g > 1 && g < N) { direct_factor = g; return false; }
            if (g == N) return false;
            denom = mont.mul(denom, mont.to_mont(lp));
            return true;
        };
        for (size_t k = 0; k < iu; ++k) {
            if (!absorb_lp(path_u[k])) return direct_factor != 0;
        }
        for (size_t k = 0; k + 1 < iv; ++k) {
            if (!absorb_lp(path_v[k])) return direct_factor != 0;
        }

        u128 denom_inv = mont.inv_mont(denom, &direct_factor);
        if (direct_factor != 0) return true;
        if (denom_inv == 0) return false;

        u128 final_x = mont.from_mont(mont.mul(prod_x, denom_inv));
        fulls.push_back(SparseRel{final_x, comb_sign, comb_exp2, std::move(comb_exps)});
        ++n_lp_combined;
        return true;
    }

    // Add a candidate given (x_mod, sign_bit, smooth_part, cofactor) + optional extra FB exponents
    bool add_candidate(
        u128 x_mod,
        u8 sign_bit,
        u128 smooth_part,
        u128 cofactor,
        u16 extra_exp2 = 0,
        const std::vector<std::pair<u16, u16>>* extra_exps = nullptr
    ) {
        if (direct_factor != 0) return true;
        if (cofactor == 0) return false;

        u64 L1 = 1, L2 = 1;
        if (cofactor == 1) {
            // Full relation
        } else if (cofactor <= lp_bound) {
            u64 c64 = (u64)cofactor;
            u128 g = gcd_u128(c64, N);
            if (g > 1 && g < N) { direct_factor = g; return true; }
            if (!is_prime_u64(c64)) return false;
            L1 = c64;
        } else if (allow_2lp && cofactor <= lp2_bound) {
            u64 c64 = (u64)cofactor;
            if (is_prime_u64(c64)) return false; // single prime > lp_bound
            u64 f = split_composite_u64(c64);
            if (f <= 1 || f >= c64) return false;
            u64 f2 = c64 / f;
            if (f > lp_bound || f2 > lp_bound) return false;
            if (!is_prime_u64(f) || !is_prime_u64(f2)) return false;
            u128 g1 = gcd_u128(f, N);
            if (g1 > 1 && g1 < N) { direct_factor = g1; return true; }
            u128 g2 = gcd_u128(f2, N);
            if (g2 > 1 && g2 < N) { direct_factor = g2; return true; }
            L1 = f;
            L2 = f2;
        } else {
            return false;
        }

        u16 e2 = 0;
        std::vector<std::pair<u16, u16>> exps;
        if (!factor_smooth_part(smooth_part, e2, exps)) return false;
        e2 = (u16)(e2 + extra_exp2);
        if (extra_exps && !extra_exps->empty()) {
            add_sparse_exps(exps, *extra_exps);
        }
        return add_factored_relation(x_mod, sign_bit, e2, std::move(exps), L1, L2);
    }

    // Word-packed GF(2) Gaussian elimination over all collected full relations.
    // Returns {{p, q}, nullspace_dim, la_time_s} (p=0 if not found).
    struct LAResult {
        u128 p = 0;
        u128 q = 0;
        size_t null_dim = 0;
        double la_s = 0.0;
    };

    LAResult solve_gf2() const {
        double t0 = now_sec();
        LAResult res;
        if (direct_factor > 1 && direct_factor < N) {
            u128 other = N / direct_factor;
            res.p = std::min(direct_factor, other);
            res.q = std::max(direct_factor, other);
            res.la_s = now_sec() - t0;
            return res;
        }

        const size_t n_rows = fulls.size();
        if (n_rows == 0) {
            res.la_s = now_sec() - t0;
            return res;
        }

        const size_t W_col = (n_cols + 63) / 64;
        const size_t W_row = (n_rows + 63) / 64;

        // Dense pivot table indexed by pivot column bit [0 .. n_cols - 1]
        std::vector<int> piv_row_of_col(n_cols, -1);
        std::vector<u64> mat(n_rows * W_col, 0);
        std::vector<u64> hist(n_rows * W_row, 0);
        std::vector<size_t> null_rows;

        for (size_t r = 0; r < n_rows; ++r) {
            u64* row = mat.data() + r * W_col;
            u64* comb = hist.data() + r * W_row;
            const auto& rel = fulls[r];
            if (rel.sign_bit & 1) row[0] |= 1ULL;
            if (rel.exp2 & 1) row[0] |= 2ULL;
            for (const auto& [idx, e] : rel.exps) {
                if (e & 1) {
                    size_t col = (size_t)idx + 2;
                    row[col >> 6] |= (1ULL << (col & 63));
                }
            }
            comb[r >> 6] |= (1ULL << (r & 63));

            // Eliminate against existing pivots from MSB down to LSB
            bool reduced_to_zero = true;
            for (size_t w = W_col; w-- > 0;) {
                while (row[w] != 0) {
                    int bit = 63 - __builtin_clzll(row[w]);
                    size_t col = (w << 6) + (size_t)bit;
                    int prow = piv_row_of_col[col];
                    if (prow < 0) {
                        piv_row_of_col[col] = (int)r;
                        reduced_to_zero = false;
                        break;
                    }
                    const u64* __restrict p_mat = mat.data() + (size_t)prow * W_col;
                    const u64* __restrict p_hist = hist.data() + (size_t)prow * W_row;
                    for (size_t j = 0; j <= w; ++j) row[j] ^= p_mat[j];
                    for (size_t j = 0; j < W_row; ++j) comb[j] ^= p_hist[j];
                }
                if (!reduced_to_zero) break;
            }
            if (reduced_to_zero) {
                null_rows.push_back(r);
            }
        }

        res.null_dim = null_rows.size();
        const size_t K = odd_primes.size();
        std::vector<u32> total_exps(K, 0);

        for (size_t nr : null_rows) {
            const u64* comb = hist.data() + nr * W_row;
            u128 X_m = mont.r_mod;
            u32 total_e2 = 0;
            std::fill(total_exps.begin(), total_exps.end(), 0);

            for (size_t w = 0; w < W_row; ++w) {
                u64 word = comb[w];
                while (word) {
                    int b = __builtin_ctzll(word);
                    word &= (word - 1);
                    size_t r_idx = (w << 6) + (size_t)b;
                    const auto& rel = fulls[r_idx];
                    X_m = mont.mul(X_m, mont.to_mont(rel.x_mod));
                    total_e2 += rel.exp2;
                    for (const auto& [idx, e] : rel.exps) {
                        total_exps[idx] += e;
                    }
                }
            }

            u128 Y_m = mont.pow_u64(mont.to_mont(2), total_e2 >> 1);
            for (size_t idx = 0; idx < K; ++idx) {
                u32 e = total_exps[idx];
                if (e) {
                    Y_m = mont.mul(Y_m, mont.pow_u64(mont.to_mont(odd_primes[idx]), e >> 1));
                }
            }

            u128 X = mont.from_mont(X_m);
            u128 Y = mont.from_mont(Y_m);
            u128 diff = mont.sub(X, Y);
            u128 g = gcd_u128(diff, N);
            if (g > 1 && g < N) {
                u128 other = N / g;
                res.p = std::min(g, other);
                res.q = std::max(g, other);
                res.la_s = now_sec() - t0;
                return res;
            }
            u128 sum = mont.add(X, Y);
            g = gcd_u128(sum, N);
            if (g > 1 && g < N) {
                u128 other = N / g;
                res.p = std::min(g, other);
                res.q = std::max(g, other);
                res.la_s = now_sec() - t0;
                return res;
            }
        }

        res.la_s = now_sec() - t0;
        return res;
    }
};

} // namespace open3
