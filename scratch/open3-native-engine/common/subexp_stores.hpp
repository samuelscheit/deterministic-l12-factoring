#pragma once

#include "block_lanczos.hpp"
#include "factor_common.hpp"
#include "mont128.hpp"
#include "qform.hpp"
#include "u256_mont.hpp"

#include <gmp.h>

#include <algorithm>
#include <atomic>
#include <cassert>
#include <cstdint>
#include <thread>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>

namespace open3 {

// =============================================================================
// 1. Universal Sparse GF(2) Solver: SGE + Montgomery Block Lanczos (Dense < 512)
//    Shared by BOTH RelationStore (QS/MPQS/SIQS), ClassGroupRelationStore, & GNFS!
// =============================================================================

using GF2NullResult = GF2SolveResult;

inline void xor_sorted_u32(std::vector<u32>& dst, const std::vector<u32>& src) {
    xor_sorted_u32_bl(dst, src);
}

inline GF2NullResult solve_gf2_sge(
    size_t n_cols,
    const std::vector<std::vector<u32>>& sparse_rows,
    size_t max_null_vecs = 48,
    int n_threads = 1,
    bool force_dense = false
) {
    return solve_gf2_sparse(n_cols, sparse_rows, max_null_vecs, n_threads, force_dense);
}

// =============================================================================
// 2. Multi-Limb Congruence-of-Squares Relation Store (up to 256b / 512b N)
//    Exact 1LP + 2LP Spanning-Forest Cycle Combiner + Mont<NL> + Block Lanczos!
// =============================================================================

template <int NL>
struct SparseRelLimb {
    UInt<NL> x_mod;
    u8 sign_bit;
    u16 exp2;
    std::vector<std::pair<u32, u16>> exps; // sorted by fb_idx (u32 supports K > 65535!)
};

using SparseRel256 = SparseRelLimb<4>;
using SparseRel512 = SparseRelLimb<8>;

inline void add_sparse_exps_u32(
    std::vector<std::pair<u32, u16>>& dst,
    const std::vector<std::pair<u32, u16>>& src
) {
    if (src.empty()) return;
    if (dst.empty()) { dst = src; return; }
    std::vector<std::pair<u32, u16>> merged;
    merged.reserve(dst.size() + src.size());
    size_t i = 0, j = 0;
    while (i < dst.size() && j < src.size()) {
        if (dst[i].first < src[j].first) merged.push_back(dst[i++]);
        else if (dst[i].first > src[j].first) merged.push_back(src[j++]);
        else {
            merged.push_back({dst[i].first, (u16)(dst[i].second + src[j].second)});
            ++i; ++j;
        }
    }
    while (i < dst.size()) merged.push_back(dst[i++]);
    while (j < src.size()) merged.push_back(src[j++]);
    dst.swap(merged);
}

template <int NL>
struct RelationStoreLimb {
    using Int = UInt<NL>;
    using Mont = MontInt<NL>;
    using Rel = SparseRelLimb<NL>;

    Int N;
    mpz_t mpN;
    Mont mont;
    const std::vector<u32>& odd_primes;
    u64 lp_bound;
    u64 lp2_bound;
    bool allow_2lp;
    size_t n_cols;
    size_t max_partials; // bounded memory guard for 1LP/2LP spanning forest

    std::vector<Rel> fulls;
    Int direct_factor = Int::from_u64(0);

    size_t n_direct_fulls = 0;
    size_t n_1lp_partials = 0;
    size_t n_2lp_partials = 0;
    size_t n_lp_combined = 0;

    std::unordered_set<Int, UIntHash<NL>> seen_x;

    struct ForestNode {
        u64 parent = 0;
        u32 edge_rel_idx = 0;
        u32 comp_size = 1;
    };
    std::unordered_map<u64, ForestNode> forest;
    std::vector<Rel> partial_rels;

    RelationStoreLimb(
        const mpz_t modN,
        const std::vector<u32>& primes,
        u64 lp1,
        u64 lp2 = 0,
        bool use_2lp = true,
        size_t partial_cap = 2500000
    )
        : N(Int::from_mpz(modN)),
          mont(N),
          odd_primes(primes),
          lp_bound(lp1),
          lp2_bound(lp2),
          allow_2lp(use_2lp && lp2 > lp1),
          n_cols(2 + primes.size()),
          max_partials(partial_cap) {
        mpz_init_set(mpN, modN);
        forest[1] = ForestNode{0, 0, 1};
    }

    ~RelationStoreLimb() { mpz_clear(mpN); }
    RelationStoreLimb(const RelationStoreLimb&) = delete;
    RelationStoreLimb& operator=(const RelationStoreLimb&) = delete;

    bool modinv_modN(Int& inv_out, const Int& a) {
        mpz_t ma, minv, mg;
        mpz_init(ma); mpz_init(minv); mpz_init(mg);
        a.to_mpz(ma);
        int ok = mpz_invert(minv, ma, mpN);
        if (ok) {
            inv_out = Int::from_mpz(minv);
            mpz_clear(ma); mpz_clear(minv); mpz_clear(mg);
            return true;
        }
        mpz_gcd(mg, ma, mpN);
        if (mpz_cmp_ui(mg, 1) > 0 && mpz_cmp(mg, mpN) < 0) {
            direct_factor = Int::from_mpz(mg);
        }
        mpz_clear(ma); mpz_clear(minv); mpz_clear(mg);
        return false;
    }

    bool check_gcd_u64(u64 v) {
        if (v <= 1) return false;
        u64 rem = (u64)mpz_fdiv_ui(mpN, v);
        u64 g = gcd_u64(rem, v);
        if (g > 1) {
            direct_factor = Int::from_u64(g);
            return true;
        }
        return false;
    }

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

    void reroot(u64 v) {
        auto path = path_to_root(v);
        if (path.size() <= 1) return;
        u64 old_root = path.back();
        u32 total_sz = forest[old_root].comp_size;
        std::vector<u32> edges(path.size() - 1);
        for (size_t i = 0; i + 1 < path.size(); ++i) edges[i] = forest[path[i]].edge_rel_idx;
        forest[v].parent = 0;
        forest[v].edge_rel_idx = 0;
        forest[v].comp_size = total_sz;
        for (size_t i = 0; i + 1 < path.size(); ++i) {
            forest[path[i + 1]].parent = path[i];
            forest[path[i + 1]].edge_rel_idx = edges[i];
        }
    }

    bool add_factored_relation(
        const Int& x_mod_in,
        u8 sign_bit,
        u16 exp2,
        std::vector<std::pair<u32, u16>>&& exps,
        u64 L1,
        u64 L2
    ) {
        if (!direct_factor.is_zero()) return true;
        Int x_mod = x_mod_in;
        if (x_mod.cmp_ge(N)) {
            mpz_t mx; mpz_init(mx); x_mod.to_mpz(mx); mpz_mod(mx, mx, mpN);
            x_mod = Int::from_mpz(mx); mpz_clear(mx);
        }
        if (x_mod.is_zero()) return false;
        Int nx_neg = Int::sub_raw(N, x_mod);
        Int x_canon = (x_mod < nx_neg) ? x_mod : nx_neg;
        if (!seen_x.insert(x_canon).second) return false;

        if (L1 > 1 && L1 == L2) {
            Int invL;
            if (!modinv_modN(invL, Int::from_u64(L1))) return !direct_factor.is_zero();
            Int nx = mont.from_mont(mont.mul(mont.to_mont(x_mod), mont.to_mont(invL)));
            fulls.push_back(Rel{nx, sign_bit, exp2, std::move(exps)});
            ++n_direct_fulls;
            return true;
        }

        if (L1 == 1 && L2 == 1) {
            fulls.push_back(Rel{x_mod, sign_bit, exp2, std::move(exps)});
            ++n_direct_fulls;
            return true;
        }

        u64 u = std::min(L1, L2);
        u64 v = std::max(L1, L2);
        if (u == 1) ++n_1lp_partials;
        else ++n_2lp_partials;

        // Bounded-memory mode: if partial store hit cap, only close cycles on existing vertices!
        bool at_cap = (partial_rels.size() >= max_partials);
        if (at_cap && (forest.find(u) == forest.end() || forest.find(v) == forest.end())) {
            return false;
        }
        if (forest.find(u) == forest.end()) forest[u] = ForestNode{0, 0, 1};
        if (forest.find(v) == forest.end()) forest[v] = ForestNode{0, 0, 1};

        auto path_u = path_to_root(u);
        auto path_v = path_to_root(v);
        u64 root_u = path_u.back();
        u64 root_v = path_v.back();

        if (root_u != root_v) {
            if (at_cap) return false;
            u32 sz_u = forest[root_u].comp_size;
            u32 sz_v = forest[root_v].comp_size;
            u32 rel_idx = (u32)partial_rels.size();
            partial_rels.push_back(Rel{x_mod, sign_bit, exp2, std::move(exps)});
            if (root_v == 1 || (root_u != 1 && sz_u < sz_v)) {
                reroot(u);
                forest[u].parent = v;
                forest[u].edge_rel_idx = rel_idx;
                forest[root_v].comp_size = sz_u + sz_v;
            } else {
                reroot(v);
                forest[v].parent = u;
                forest[v].edge_rel_idx = rel_idx;
                forest[root_u].comp_size = sz_u + sz_v;
            }
            return false;
        }

        // Cycle formed!
        size_t iu = path_u.size(), iv = path_v.size();
        while (iu > 1 && iv > 1 && path_u[iu - 2] == path_v[iv - 2]) { --iu; --iv; }
        const size_t cycle_len = 1 + (iu - 1) + (iv - 1);
        if (cycle_len > 12) return false;

        Int prod_x = mont.to_mont(x_mod);
        u8 comb_sign = sign_bit;
        u16 comb_exp2 = exp2;
        std::vector<std::pair<u32, u16>> comb_exps = std::move(exps);

        auto absorb = [&](u32 ridx) {
            const auto& r = partial_rels[ridx];
            prod_x = mont.mul(prod_x, mont.to_mont(r.x_mod));
            comb_sign ^= r.sign_bit;
            comb_exp2 = (u16)(comb_exp2 + r.exp2);
            add_sparse_exps_u32(comb_exps, r.exps);
        };
        for (size_t k = 0; k + 1 < iu; ++k) absorb(forest[path_u[k]].edge_rel_idx);
        for (size_t k = 0; k + 1 < iv; ++k) absorb(forest[path_v[k]].edge_rel_idx);

        Int denom = mont.r_mod;
        auto absorb_lp = [&](u64 lp) -> bool {
            if (lp <= 1) return true;
            if (check_gcd_u64(lp)) return false;
            denom = mont.mul(denom, mont.to_mont(Int::from_u64(lp)));
            return true;
        };
        for (size_t k = 0; k < iu; ++k) if (!absorb_lp(path_u[k])) return !direct_factor.is_zero();
        for (size_t k = 0; k + 1 < iv; ++k) if (!absorb_lp(path_v[k])) return !direct_factor.is_zero();

        Int denom_std = mont.from_mont(denom);
        Int denom_inv_std;
        if (!modinv_modN(denom_inv_std, denom_std)) return !direct_factor.is_zero();

        Int final_x = mont.from_mont(mont.mul(prod_x, mont.to_mont(denom_inv_std)));
        fulls.push_back(Rel{final_x, comb_sign, comb_exp2, std::move(comb_exps)});
        ++n_lp_combined;
        return true;
    }

    struct LAResult {
        bool found = false;
        std::string p_str;
        std::string q_str;
        size_t null_dim = 0;
        size_t sge_rows = 0;
        size_t sge_cols = 0;
        size_t bl_iters = 0;
        bool used_block_lanczos = false;
        double la_s = 0.0;
    };

    LAResult solve_gf2(int n_threads = 1) const {
        double t0 = now_sec();
        LAResult res;
        if (!direct_factor.is_zero()) {
            mpz_t mp_f, mp_q;
            mpz_init(mp_f); mpz_init(mp_q);
            direct_factor.to_mpz(mp_f);
            if (mpz_cmp_ui(mp_f, 1) > 0 && mpz_cmp(mp_f, mpN) < 0 && mpz_divisible_p(mpN, mp_f)) {
                mpz_divexact(mp_q, mpN, mp_f);
                if (mpz_cmp(mp_f, mp_q) > 0) mpz_swap(mp_f, mp_q);
                res.found = true;
                res.p_str = mpz_to_str(mp_f);
                res.q_str = mpz_to_str(mp_q);
                mpz_clear(mp_f); mpz_clear(mp_q);
                res.la_s = now_sec() - t0;
                return res;
            }
            mpz_clear(mp_f); mpz_clear(mp_q);
        }

        const size_t n_rows = fulls.size();
        if (n_rows == 0) { res.la_s = now_sec() - t0; return res; }

        std::vector<std::vector<u32>> sparse_rows(n_rows);
        for (size_t r = 0; r < n_rows; ++r) {
            auto& sr = sparse_rows[r];
            const auto& rel = fulls[r];
            sr.reserve(rel.exps.size() + 2);
            if (rel.sign_bit & 1) sr.push_back(0);
            if (rel.exp2 & 1) sr.push_back(1);
            for (const auto& [idx, e] : rel.exps) {
                if (e & 1) sr.push_back(idx + 2);
            }
        }

        auto gres = solve_gf2_sparse(n_cols, sparse_rows, 48, n_threads);
        res.null_dim = gres.null_vecs.size();
        res.sge_rows = gres.active_rows_after_sge;
        res.sge_cols = gres.active_cols_after_sge;
        res.bl_iters = gres.bl_iters;
        res.used_block_lanczos = gres.used_block_lanczos;

        const size_t K = odd_primes.size();
        std::vector<u32> total_exps(K, 0);
        mpz_t mp_d, mp_g, mp_other;
        mpz_init(mp_d); mpz_init(mp_g); mpz_init(mp_other);

        for (const auto& vec : gres.null_vecs) {
            Int X_m = mont.r_mod;
            u32 total_e2 = 0;
            std::fill(total_exps.begin(), total_exps.end(), 0);
            for (u32 r_idx : vec) {
                const auto& rel = fulls[r_idx];
                X_m = mont.mul(X_m, mont.to_mont(rel.x_mod));
                total_e2 += rel.exp2;
                for (const auto& [idx, e] : rel.exps) total_exps[idx] += e;
            }
            Int Y_m = mont.pow_u64(mont.to_mont(Int::from_u64(2)), total_e2 >> 1);
            for (size_t idx = 0; idx < K; ++idx) {
                u32 e = total_exps[idx];
                if (e) {
                    Y_m = mont.mul(Y_m, mont.pow_u64(mont.to_mont(Int::from_u64(odd_primes[idx])), e >> 1));
                }
            }
            Int X = mont.from_mont(X_m);
            Int Y = mont.from_mont(Y_m);

            Int cands[2] = {mont.sub(X, Y), mont.add(X, Y)};
            for (const Int& d : cands) {
                d.to_mpz(mp_d);
                mpz_gcd(mp_g, mp_d, mpN);
                if (mpz_cmp_ui(mp_g, 1) > 0 && mpz_cmp(mp_g, mpN) < 0) {
                    mpz_divexact(mp_other, mpN, mp_g);
                    if (mpz_cmp(mp_g, mp_other) > 0) mpz_swap(mp_g, mp_other);
                    res.found = true;
                    res.p_str = mpz_to_str(mp_g);
                    res.q_str = mpz_to_str(mp_other);
                    mpz_clear(mp_d); mpz_clear(mp_g); mpz_clear(mp_other);
                    res.la_s = now_sec() - t0;
                    return res;
                }
            }
        }

        mpz_clear(mp_d); mpz_clear(mp_g); mpz_clear(mp_other);
        res.la_s = now_sec() - t0;
        return res;
    }
};

using RelationStore256 = RelationStoreLimb<4>;
using RelationStore512 = RelationStoreLimb<8>;

// =============================================================================
// 3. Exact Signed Class-Group Relation Store (Cl(-kN), arbitrary bits!)
//    Supports Orientation-Matched 1LP + 2LP Spanning-Forest Cycles + Seysen GF(2)
// =============================================================================

struct SignedCGVec {
    i32 e2 = 0;
    std::vector<std::pair<u32, i32>> exps; // sorted by fb_idx, non-zero signed exponents!
};

inline void add_signed_cg_vec(SignedCGVec& dst, const SignedCGVec& src, int mult) {
    dst.e2 += mult * src.e2;
    if (src.exps.empty()) return;
    std::vector<std::pair<u32, i32>> out;
    out.reserve(dst.exps.size() + src.exps.size());
    size_t i = 0, j = 0;
    while (i < dst.exps.size() && j < src.exps.size()) {
        if (dst.exps[i].first < src.exps[j].first) {
            out.push_back(dst.exps[i++]);
        } else if (dst.exps[i].first > src.exps[j].first) {
            i32 v = mult * src.exps[j].second;
            if (v != 0) out.push_back({src.exps[j].first, v});
            ++j;
        } else {
            i32 v = dst.exps[i].second + mult * src.exps[j].second;
            if (v != 0) out.push_back({dst.exps[i].first, v});
            ++i; ++j;
        }
    }
    while (i < dst.exps.size()) out.push_back(dst.exps[i++]);
    while (j < src.exps.size()) {
        i32 v = mult * src.exps[j].second;
        if (v != 0) out.push_back({src.exps[j].first, v});
        ++j;
    }
    dst.exps.swap(out);
}

inline u64 hash_canonical_cg_vec(const SignedCGVec& v) {
    int sign = 1;
    if (v.e2 != 0) sign = (v.e2 < 0) ? -1 : 1;
    else if (!v.exps.empty()) sign = (v.exps[0].second < 0) ? -1 : 1;
    u64 h = (u64)(u32)(sign * v.e2) * 0x9e3779b97f4a7c15ULL;
    for (const auto& [idx, e] : v.exps) {
        u64 kv = ((u64)idx << 32) | (u32)(sign * e);
        h ^= kv + 0xbf58476d1ce4e5b9ULL + (h << 6) + (h >> 2);
    }
    return h;
}

struct ClassGroupRelationStore {
    mpz_t mpN;
    mpz_t delta; // -k * N === 1 (mod 4)
    const std::vector<u32>& odd_primes;
    const std::vector<u32>& b_roots; // odd b_p in [1, p-1]
    bool has_p2;
    u64 k_mult;
    u64 B_sq;
    u64 lp_bound;
    u64 lp2_bound;
    bool allow_2lp;
    size_t n_cols; // (has_p2 ? 1 : 0) + odd_primes.size()

    std::vector<SignedCGVec> fulls;
    std::string direct_factor_p, direct_factor_q;
    bool has_direct_factor = false;

    size_t n_direct_fulls = 0;
    size_t n_1lp_partials = 0;
    size_t n_2lp_partials = 0;
    size_t n_lp_combined = 0;

    std::unordered_set<u64> seen_key_hashes;
    std::unordered_set<u64> seen_vec_hashes;

    // Oriented partial relation edge: M_vec == s_u * [p_u] + s_v * [p_v] in Cl(Delta)
    // where u < v (u=1 for 1LP with s_u = 0, s_v in {+1, -1}; u>1 for 2LP with s_u, s_v in {+1,-1}).
    struct PartialEdge {
        SignedCGVec vec;
        u64 u, v;
        i8 s_u, s_v;
    };
    struct ForestNode {
        u64 parent = 0;
        u32 edge_idx = 0;
        u32 comp_size = 1;
    };
    std::unordered_map<u64, ForestNode> forest;
    std::vector<PartialEdge> partial_edges;

    ClassGroupRelationStore(
        const mpz_t modN,
        const mpz_t disc_neg,
        const std::vector<u32>& primes,
        const std::vector<u32>& broots,
        bool p2_splits,
        u64 lp1,
        u64 lp2 = 0,
        bool use_2lp = true,
        u64 k_multiplier = 1
    )
        : odd_primes(primes),
          b_roots(broots),
          has_p2(p2_splits),
          k_mult(k_multiplier),
          B_sq(primes.empty() ? 4ULL : (u64)primes.back() * (u64)primes.back()),
          lp_bound(lp1),
          lp2_bound(lp2),
          allow_2lp(use_2lp && lp2 > lp1),
          n_cols((p2_splits ? 1 : 0) + primes.size()) {
        mpz_init_set(mpN, modN);
        mpz_init_set(delta, disc_neg);
        forest[1] = ForestNode{0, 0, 1};
    }

    ~ClassGroupRelationStore() {
        mpz_clear(mpN);
        mpz_clear(delta);
    }
    ClassGroupRelationStore(const ClassGroupRelationStore&) = delete;
    ClassGroupRelationStore& operator=(const ClassGroupRelationStore&) = delete;

    bool check_direct_u64(u64 v) {
        if (v <= 1) return false;
        u64 rem = (u64)mpz_fdiv_ui(mpN, v);
        u64 g = gcd_u64(rem, v);
        if (g > 1) {
            mpz_t mf, mq;
            mpz_init_set_ui(mf, g); mpz_init(mq);
            if (mpz_cmp(mf, mpN) < 0 && mpz_divisible_p(mpN, mf)) {
                mpz_divexact(mq, mpN, mf);
                if (mpz_cmp(mf, mq) > 0) mpz_swap(mf, mq);
                direct_factor_p = mpz_to_str(mf);
                direct_factor_q = mpz_to_str(mq);
                has_direct_factor = true;
            }
            mpz_clear(mf); mpz_clear(mq);
            return has_direct_factor;
        }
        return false;
    }

    // Factor verified smooth u128 norm `a` with form middle coeff `b_signed` (i128) into SignedCGVec!
    bool decompose_smooth_norm(u128 a, i128 b_signed, SignedCGVec& out) const {
        out.e2 = 0;
        out.exps.clear();
        if (a == 0) return false;
        int tz = ctz_u128(a);
        if (tz > 0) {
            if (!has_p2) return false;
            // b === 1 (mod 4) => +tz, else -tz
            u64 b_mod4 = (u64)(((b_signed % 4) + 4) & 3);
            out.e2 = (b_mod4 == 1) ? tz : -tz;
        }
        u128 rem = a >> tz;
        if (rem == 1) return true;
        const size_t K = odd_primes.size();
        for (size_t idx = 0; idx < K; ++idx) {
            u32 p = odd_primes[idx];
            if ((u128)p * p > rem) break;
            if (rem % p == 0) {
                i32 e = 0;
                do { rem /= p; ++e; } while (rem % p == 0);
                u64 b_mod_p = mod_i128_u64(b_signed, p);
                i32 s_e = (b_mod_p == b_roots[idx]) ? e : -e;
                out.exps.push_back({(u32)idx, s_e});
                if (rem == 1) return true;
            }
        }
        if (rem > 1) {
            if (rem > odd_primes.back()) return false;
            u32 r32 = (u32)rem;
            auto it = std::lower_bound(odd_primes.begin(), odd_primes.end(), r32);
            if (it != odd_primes.end() && *it == r32) {
                u32 idx = (u32)(it - odd_primes.begin());
                u64 b_mod_p = mod_i128_u64(b_signed, r32);
                i32 s_e = (b_mod_p == b_roots[idx]) ? 1 : -1;
                out.exps.push_back({idx, s_e});
                return true;
            }
            return false;
        }
        return true;
    }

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

    void reroot(u64 v) {
        auto path = path_to_root(v);
        if (path.size() <= 1) return;
        u64 old_root = path.back();
        u32 total_sz = forest[old_root].comp_size;
        std::vector<u32> edges(path.size() - 1);
        for (size_t i = 0; i + 1 < path.size(); ++i) edges[i] = forest[path[i]].edge_idx;
        forest[v].parent = 0;
        forest[v].edge_idx = 0;
        forest[v].comp_size = total_sz;
        for (size_t i = 0; i + 1 < path.size(); ++i) {
            forest[path[i + 1]].parent = path[i];
            forest[path[i + 1]].edge_idx = edges[i];
        }
    }

    // Ingest relation [LHS] = [(rhs_smooth * cof, rhs_b, ...)] in Cl(Delta)
    bool add_relation(
        u64 dedup_hash,
        const SignedCGVec& lhs_vec,
        u128 rhs_smooth,
        i128 rhs_b,
        u128 cofactor
    ) {
        if (has_direct_factor) return true;
        if (cofactor == 0) return false;

        u64 L1 = 1, L2 = 1;
        if (cofactor == 1) {
            // direct full
        } else if (cofactor <= lp_bound) {
            u64 c64 = (u64)cofactor;
            if (k_mult > 1 && gcd_u64(k_mult, c64) > 1) return false;
            if (check_direct_u64(c64)) return true;
            // After Bernstein removes all split primes <= B and gcd(k, c64) == 1,
            // any odd cofactor < B^2 dividing b^2 + kN MUST be prime!
            if (c64 >= B_sq && !is_prime_u64(c64)) return false;
            L1 = c64;
        } else if (allow_2lp && cofactor <= lp2_bound) {
            u64 c64 = (u64)cofactor;
            if (k_mult > 1 && gcd_u64(k_mult, c64) > 1) return false;
            // Fast 30 ns base-2 SPRP reject for large primes > lp_bound before splitting!
            if (is_prp2_u64(c64)) return false;
            u64 f = split_composite_u64(c64, 2048);
            if (f <= 1 || f >= c64) return false;
            u64 f2 = c64 / f;
            if (f > lp_bound || f2 > lp_bound) return false;
            if ((f >= B_sq && !is_prime_u64(f)) || (f2 >= B_sq && !is_prime_u64(f2))) return false;
            if (check_direct_u64(f) || check_direct_u64(f2)) return true;
            L1 = f;
            L2 = f2;
        } else {
            return false;
        }

        if (!seen_key_hashes.insert(dedup_hash).second) return false;

        SignedCGVec rhs_vec;
        if (!decompose_smooth_norm(rhs_smooth, rhs_b, rhs_vec)) return false;

        // Net vector: M = LHS - RHS_smooth == +s1*[p_L1] + s2*[p_L2] in Cl(Delta)
        SignedCGVec net = lhs_vec;
        add_signed_cg_vec(net, rhs_vec, -1);

        // Special case: L1 == L2 > 1
        if (L1 > 1 && L1 == L2) {
            // Norm is L1^2, form is primitive => same ideal p_L1^2 (cannot cancel unless we skip or keep!)
            // Since a primitive form with L^2 | c cannot have p_L * p_L^-1 = (L), skip L1 == L2!
            return false;
        }

        // Direct full relation
        if (L1 == 1 && L2 == 1) {
            if (net.e2 == 0 && net.exps.empty()) return false;
            u64 vh = hash_canonical_cg_vec(net);
            if (!seen_vec_hashes.insert(vh).second) return false;
            fulls.push_back(std::move(net));
            ++n_direct_fulls;
            return true;
        }

        // Compute canonical ideal signs: s(L) = +1 iff (rhs_b mod L) <= L/2, else -1
        auto lp_sign = [&](u64 L) -> i8 {
            u64 r = mod_i128_u64(rhs_b, L);
            if (r == 0) return 0; // ramified!
            return (r <= (L >> 1)) ? (i8)1 : (i8)-1;
        };

        u64 u = std::min(L1, L2);
        u64 v = std::max(L1, L2);
        i8 s_u = (u == 1) ? (i8)0 : lp_sign(u);
        i8 s_v = lp_sign(v);
        if ((u > 1 && s_u == 0) || s_v == 0) return false;

        if (u == 1) ++n_1lp_partials;
        else ++n_2lp_partials;

        if (forest.find(u) == forest.end()) forest[u] = ForestNode{0, 0, 1};
        if (forest.find(v) == forest.end()) forest[v] = ForestNode{0, 0, 1};

        auto path_u = path_to_root(u);
        auto path_v = path_to_root(v);
        u64 root_u = path_u.back();
        u64 root_v = path_v.back();

        if (root_u != root_v) {
            u32 sz_u = forest[root_u].comp_size;
            u32 sz_v = forest[root_v].comp_size;
            u32 eidx = (u32)partial_edges.size();
            partial_edges.push_back(PartialEdge{std::move(net), u, v, s_u, s_v});
            if (root_v == 1 || (root_u != 1 && sz_u < sz_v)) {
                reroot(u);
                forest[u].parent = v;
                forest[u].edge_idx = eidx;
                forest[root_v].comp_size = sz_u + sz_v;
            } else {
                reroot(v);
                forest[v].parent = u;
                forest[v].edge_idx = eidx;
                forest[root_u].comp_size = sz_u + sz_v;
            }
            return false;
        }

        // Fundamental cycle formed! Walk ordered vertex cycle:
        //   v_0 = LCA -> ... -> u  --[new edge]-->  v -> ... -> LCA
        size_t iu = path_u.size(), iv = path_v.size();
        while (iu > 1 && iv > 1 && path_u[iu - 2] == path_v[iv - 2]) { --iu; --iv; }
        const size_t cycle_len = 1 + (iu - 1) + (iv - 1);
        if (cycle_len > 24) return false;

        // Build ordered cycle:
        //   Start at vertex `start_v` = path_u[iu-1] (LCA; if vertex 1 is on cycle, it MUST be LCA since 1 is root!).
        //   Walk down path_u from LCA to u, cross new edge (u, v), walk up path_v from v to LCA!
        //   Each step carries an edge (pointer to PartialEdge) and its two vertices (a -> b).
        const PartialEdge new_edge{std::move(net), u, v, s_u, s_v};
        struct Step {
            const PartialEdge* pe;
            u64 from_v;
            u64 to_v;
        };
        std::vector<Step> steps;
        steps.reserve(cycle_len);
        for (size_t k = iu - 1; k-- > 0;) {
            // Tree edge connecting path_u[k] and path_u[k+1], stored at forest[path_u[k]]
            steps.push_back({&partial_edges[forest[path_u[k]].edge_idx], path_u[k + 1], path_u[k]});
        }
        steps.push_back({&new_edge, u, v});
        for (size_t k = 0; k + 1 < iv; ++k) {
            steps.push_back({&partial_edges[forest[path_v[k]].edge_idx], path_v[k], path_v[k + 1]});
        }

        auto sign_at = [](const PartialEdge& e, u64 vert) -> i8 {
            if (vert == 1) return 0;
            return (vert == e.u) ? e.s_u : e.s_v;
        };

        // Propagate edge signs sigma_k in {+1, -1} so EVERY intermediate vertex cancels to 0!
        SignedCGVec comb;
        int sigma = 1;
        add_signed_cg_vec(comb, steps[0].pe->vec, sigma);
        int start_contrib = sigma * (int)sign_at(*steps[0].pe, steps[0].from_v);
        int prev_exit_contrib = sigma * (int)sign_at(*steps[0].pe, steps[0].to_v);

        for (size_t k = 1; k < steps.size(); ++k) {
            u64 cur_v = steps[k].from_v;
            int s_in = (int)sign_at(*steps[k].pe, cur_v);
            // Want prev_exit_contrib + sigma_k * s_in == 0 => sigma_k = -prev_exit_contrib * s_in
            sigma = (cur_v == 1) ? 1 : (-prev_exit_contrib * s_in);
            add_signed_cg_vec(comb, steps[k].pe->vec, sigma);
            prev_exit_contrib = sigma * (int)sign_at(*steps[k].pe, steps[k].to_v);
        }

        // Verify closing vertex (LCA) ALSO cancels to 0!
        // Always true when LCA == 1 (100% of 1LP/mixed cycles), and 50% of pure 2LP cycles!
        u64 lca_v = steps[0].from_v;
        if (lca_v != 1 && (start_contrib + prev_exit_contrib) != 0) {
            return false;
        }

        if (comb.e2 == 0 && comb.exps.empty()) return false;
        u64 vh = hash_canonical_cg_vec(comb);
        if (!seen_vec_hashes.insert(vh).second) return false;
        fulls.push_back(std::move(comb));
        ++n_lp_combined;
        return true;
    }

    struct SeysenResult {
        bool found = false;
        std::string p_str, q_str;
        size_t null_dim = 0;
        size_t vecs_tested = 0;
        double la_s = 0.0;
    };

    // Seysen (1987) GF(2) Nullspace Ambiguous-Form Extraction via QFormMPZCtx!
    SeysenResult solve_seysen_gf2(int n_threads = 1) const {
        double t0 = now_sec();
        SeysenResult res;
        if (has_direct_factor) {
            res.found = true;
            res.p_str = direct_factor_p;
            res.q_str = direct_factor_q;
            res.la_s = now_sec() - t0;
            return res;
        }
        const size_t n_rows = fulls.size();
        if (n_rows == 0) { res.la_s = now_sec() - t0; return res; }

        const u32 col_off = has_p2 ? 1U : 0U;
        std::vector<std::vector<u32>> sparse_rows(n_rows);
        for (size_t r = 0; r < n_rows; ++r) {
            auto& sr = sparse_rows[r];
            const auto& v = fulls[r];
            sr.reserve(v.exps.size() + 1);
            if (has_p2 && (v.e2 & 1)) sr.push_back(0);
            for (const auto& [idx, e] : v.exps) {
                if (e & 1) sr.push_back(idx + col_off);
            }
        }

        auto gres = solve_gf2_sge(n_cols, sparse_rows, 48, n_threads);
        res.null_dim = gres.null_vecs.size();
        if (gres.null_vecs.empty()) {
            res.la_s = now_sec() - t0;
            return res;
        }

        // Lazily build prime forms ONLY for primes appearing in tested nullspace vectors!
        QFormMPZCtx qctx(delta);
        QFormMPZ form2;
        bool has_form2_built = false;
        std::vector<QFormMPZ> pforms(odd_primes.size());
        std::vector<u8> pform_built(odd_primes.size(), 0);

        const size_t K = odd_primes.size();
        std::vector<i64> tot_exps(K, 0);
        mpz_t fac_out, other;
        mpz_init(fac_out); mpz_init(other);

        for (const auto& vec : gres.null_vecs) {
            ++res.vecs_tested;
            i64 tot_e2 = 0;
            std::fill(tot_exps.begin(), tot_exps.end(), 0);
            for (u32 r_idx : vec) {
                const auto& rel = fulls[r_idx];
                tot_e2 += rel.e2;
                for (const auto& [idx, e] : rel.exps) tot_exps[idx] += e;
            }
            assert((tot_e2 & 1) == 0);
            QFormMPZ g = qctx.ident;
            QFormMPZ pw;
            if (has_p2 && tot_e2 != 0) {
                if (!has_form2_built) {
                    form2 = qctx.make_prime_form(2, 1);
                    has_form2_built = true;
                }
                qctx.pow_i64(pw, form2, tot_e2 >> 1);
                qctx.compose(g, g, pw);
            }
            for (size_t idx = 0; idx < K; ++idx) {
                i64 e = tot_exps[idx];
                if (e != 0) {
                    assert((e & 1) == 0);
                    if (!pform_built[idx]) {
                        pforms[idx] = qctx.make_prime_form(odd_primes[idx], b_roots[idx]);
                        pform_built[idx] = 1;
                    }
                    qctx.pow_i64(pw, pforms[idx], e >> 1);
                    qctx.compose(g, g, pw);
                }
            }
            if (qctx.try_split_ambiguous(fac_out, g, mpN)) {
                mpz_divexact(other, mpN, fac_out);
                if (mpz_cmp(fac_out, other) > 0) mpz_swap(fac_out, other);
                res.found = true;
                res.p_str = mpz_to_str(fac_out);
                res.q_str = mpz_to_str(other);
                mpz_clear(fac_out); mpz_clear(other);
                res.la_s = now_sec() - t0;
                return res;
            }
        }

        mpz_clear(fac_out); mpz_clear(other);
        res.la_s = now_sec() - t0;
        return res;
    }
};

} // namespace open3
