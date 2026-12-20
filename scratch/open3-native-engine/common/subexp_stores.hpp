#pragma once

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
// 1. Universal Word-Packed GF(2) Solver with Structured Gaussian Elimination (SGE)
//    Shared by BOTH RelationStore256 (QS/MPQS/SIQS) and ClassGroupRelationStore!
// =============================================================================

struct GF2NullResult {
    std::vector<std::vector<u32>> null_vecs; // each vec is sorted list of original row indices
    size_t active_rows_after_sge = 0;
    size_t active_cols_after_sge = 0;
    double la_s = 0.0;
};

inline void xor_sorted_u32(std::vector<u32>& dst, const std::vector<u32>& src) {
    if (src.empty()) return;
    std::vector<u32> out;
    out.reserve(dst.size() + src.size());
    size_t i = 0, j = 0;
    while (i < dst.size() && j < src.size()) {
        if (dst[i] < src[j]) out.push_back(dst[i++]);
        else if (dst[i] > src[j]) out.push_back(src[j++]);
        else { ++i; ++j; }
    }
    while (i < dst.size()) out.push_back(dst[i++]);
    while (j < src.size()) out.push_back(src[j++]);
    dst.swap(out);
}

inline GF2NullResult solve_gf2_sge(
    size_t n_cols,
    const std::vector<std::vector<u32>>& sparse_rows,
    size_t max_null_vecs = 48,
    int n_threads = 1
) {
    double t0 = now_sec();
    GF2NullResult res;
    const size_t n_orig = sparse_rows.size();
    if (n_orig == 0) {
        res.la_s = now_sec() - t0;
        return res;
    }
    n_threads = std::max(1, n_threads);

    std::vector<std::vector<u32>> rows = sparse_rows;
    std::vector<std::vector<u32>> hist_orig(n_orig);
    std::vector<u8> alive(n_orig, 1);
    for (size_t r = 0; r < n_orig; ++r) {
        hist_orig[r].push_back((u32)r);
        if (rows[r].empty()) {
            if (res.null_vecs.size() < max_null_vecs) res.null_vecs.push_back(hist_orig[r]);
            alive[r] = 0;
        }
    }

    // Structured Gaussian Elimination (SGE) for larger matrices (n_cols > 800):
    // cascading singleton pruning + sparse weight-2 & weight-3 column elimination
    if (n_cols > 800) {
        const u32 dense_protect = (u32)std::min<size_t>(n_cols / 10, 220);
        std::vector<u32> col_deg(n_cols, 0);
        std::vector<u32> col_xor_r(n_cols, 0);
        std::vector<u32> w_rows_0(n_cols), w_rows_1(n_cols), w_rows_2(n_cols);
        std::vector<u8> w_cnt(n_cols);
        std::vector<u8> touched(n_orig);

        for (int pass = 0; pass < 16; ++pass) {
            std::fill(col_deg.begin(), col_deg.end(), 0);
            std::fill(col_xor_r.begin(), col_xor_r.end(), 0);
            for (size_t r = 0; r < n_orig; ++r) {
                if (!alive[r]) continue;
                for (u32 c : rows[r]) {
                    ++col_deg[c];
                    col_xor_r[c] ^= (u32)r;
                }
            }

            // 1. Cascading singleton pruning
            size_t pruned = 0;
            std::vector<u32> q_sing;
            for (size_t c = 0; c < n_cols; ++c) {
                if (col_deg[c] == 1) q_sing.push_back((u32)c);
            }
            for (size_t qi = 0; qi < q_sing.size(); ++qi) {
                u32 c = q_sing[qi];
                if (col_deg[c] != 1) continue;
                u32 r = col_xor_r[c];
                if (!alive[r]) continue;
                alive[r] = 0;
                ++pruned;
                for (u32 c2 : rows[r]) {
                    --col_deg[c2];
                    col_xor_r[c2] ^= r;
                    if (col_deg[c2] == 1) q_sing.push_back(c2);
                }
            }

            // 2. Collect rows for sparse weight-2 and weight-3 columns (c >= dense_protect)
            std::fill(w_cnt.begin(), w_cnt.end(), 0);
            for (size_t r = 0; r < n_orig; ++r) {
                if (!alive[r]) continue;
                for (u32 c : rows[r]) {
                    if (c >= dense_protect && (col_deg[c] == 2 || col_deg[c] == 3)) {
                        u8 k = w_cnt[c]++;
                        if (k == 0) w_rows_0[c] = (u32)r;
                        else if (k == 1) w_rows_1[c] = (u32)r;
                        else if (k == 2) w_rows_2[c] = (u32)r;
                    }
                }
            }

            size_t merged = 0;
            std::fill(touched.begin(), touched.end(), 0);

            // 2a. Merge weight-2 columns
            for (size_t c = n_cols; c-- > dense_protect;) {
                if (col_deg[c] != 2 || w_cnt[c] != 2) continue;
                u32 r1 = w_rows_0[c], r2 = w_rows_1[c];
                if (r1 == r2 || !alive[r1] || !alive[r2] || touched[r1] || touched[r2]) continue;
                if (rows[r1].size() + rows[r2].size() > 160) continue;
                if (rows[r1].size() > rows[r2].size()) std::swap(r1, r2);
                xor_sorted_u32(rows[r2], rows[r1]);
                xor_sorted_u32(hist_orig[r2], hist_orig[r1]);
                alive[r1] = 0;
                touched[r1] = 1;
                touched[r2] = 1;
                ++merged;
                if (rows[r2].empty()) {
                    if (res.null_vecs.size() < max_null_vecs) res.null_vecs.push_back(hist_orig[r2]);
                    alive[r2] = 0;
                }
            }

            // 2b. Merge very sparse weight-3 columns (low fill-in pivot)
            for (size_t c = n_cols; c-- > dense_protect;) {
                if (col_deg[c] != 3 || w_cnt[c] != 3) continue;
                u32 r0 = w_rows_0[c], r1 = w_rows_1[c], r2 = w_rows_2[c];
                if (!alive[r0] || !alive[r1] || !alive[r2]) continue;
                if (touched[r0] || touched[r1] || touched[r2]) continue;
                // Pick lightest row as pivot
                if (rows[r1].size() < rows[r0].size()) std::swap(r0, r1);
                if (rows[r2].size() < rows[r0].size()) std::swap(r0, r2);
                if (rows[r0].size() > 20) continue;
                if (rows[r1].size() + rows[r0].size() > 120 || rows[r2].size() + rows[r0].size() > 120) continue;

                xor_sorted_u32(rows[r1], rows[r0]);
                xor_sorted_u32(hist_orig[r1], hist_orig[r0]);
                xor_sorted_u32(rows[r2], rows[r0]);
                xor_sorted_u32(hist_orig[r2], hist_orig[r0]);
                alive[r0] = 0;
                touched[r0] = touched[r1] = touched[r2] = 1;
                ++merged;
                if (rows[r1].empty()) {
                    if (res.null_vecs.size() < max_null_vecs) res.null_vecs.push_back(hist_orig[r1]);
                    alive[r1] = 0;
                }
                if (rows[r2].empty()) {
                    if (res.null_vecs.size() < max_null_vecs) res.null_vecs.push_back(hist_orig[r2]);
                    alive[r2] = 0;
                }
            }

            if (pruned == 0 && merged == 0) break;
        }
    }

    // Collect active rows and compute active column degrees
    std::vector<u32> active_rows;
    active_rows.reserve(n_orig);
    std::vector<u32> act_col_deg(n_cols, 0);
    for (size_t r = 0; r < n_orig; ++r) {
        if (!alive[r]) continue;
        active_rows.push_back((u32)r);
        for (u32 c : rows[r]) ++act_col_deg[c];
    }

    std::vector<u32> act_cols;
    act_cols.reserve(n_cols);
    for (size_t c = 0; c < n_cols; ++c) {
        if (act_col_deg[c] > 0) act_cols.push_back((u32)c);
    }

    const size_t R = active_rows.size();
    const size_t C = act_cols.size();
    res.active_rows_after_sge = R;
    res.active_cols_after_sge = C;
    if (R == 0 || C == 0) {
        res.la_s = now_sec() - t0;
        return res;
    }

    // Sort active columns by INCREASING degree -> sparse rows at top of A = M^T!
    std::sort(act_cols.begin(), act_cols.end(), [&](u32 a, u32 b) {
        return (act_col_deg[a] != act_col_deg[b]) ? (act_col_deg[a] < act_col_deg[b]) : (a < b);
    });
    std::vector<int> col_map(n_cols, -1);
    for (size_t i = 0; i < C; ++i) col_map[act_cols[i]] = (int)i;

    // Build transposed matrix A = M^T (C rows x R columns, word-packed with W_row u64s/row, ZERO hist array!)
    const size_t W_row = (R + 63) / 64;
    std::vector<u64> A(C * W_row, 0);
    for (size_t r = 0; r < R; ++r) {
        const size_t wr = r >> 6;
        const u64 bit = 1ULL << (r & 63);
        for (u32 c : rows[active_rows[r]]) {
            size_t row_idx = (size_t)col_map[c];
            A[row_idx * W_row + wr] |= bit;
        }
    }

    // Optional persistent lightweight worker pool for parallel dense row XORs
    // Cap at 8 threads to stay inside a single NUMA/die L2/SLC domain and avoid tiny-barrier ping-pong!
    const int eff_threads = std::min(n_threads, 8);
    const int n_workers = (eff_threads > 1 && C >= 2000) ? (eff_threads - 1) : 0;
    std::atomic<u64> epoch{0};
    std::atomic<int> done_cnt{0};
    bool pool_stop = false;
    const u64* job_piv = nullptr;
    const u32* job_targets = nullptr;
    size_t job_n_targets = 0;
    size_t job_w0 = 0;
    std::vector<std::thread> workers;
    workers.reserve((size_t)n_workers);

    auto run_slice = [&](size_t t_beg, size_t t_end) {
        const u64* __restrict piv = job_piv;
        const size_t w0 = job_w0;
        for (size_t ti = t_beg; ti < t_end; ++ti) {
            u64* __restrict dst = A.data() + (size_t)job_targets[ti] * W_row;
            for (size_t w = w0; w < W_row; ++w) dst[w] ^= piv[w];
        }
    };

    for (int tid = 0; tid < n_workers; ++tid) {
        workers.emplace_back([&, tid]() {
            u64 my_epoch = 0;
            while (true) {
                int spins = 0;
                while (epoch.load(std::memory_order_acquire) == my_epoch) {
                    if (++spins > 256) std::this_thread::yield();
                }
                my_epoch = epoch.load(std::memory_order_acquire);
                if (pool_stop) break;
                const size_t total_t = (size_t)(n_workers + 1);
                const size_t t_idx = (size_t)(tid + 1);
                const size_t beg = (job_n_targets * t_idx) / total_t;
                const size_t end = (job_n_targets * (t_idx + 1)) / total_t;
                run_slice(beg, end);
                done_cnt.fetch_add(1, std::memory_order_release);
            }
        });
    }

    // Right-looking upper-triangular elimination on A = M^T
    std::vector<u32> piv_row_idx;
    std::vector<u32> piv_col;
    piv_row_idx.reserve(C);
    piv_col.reserve(C);
    std::vector<u8> is_piv_col(R, 0);
    std::vector<u32> targets;
    targets.reserve(C);

    for (size_t k = 0; k < C; ++k) {
        const u64* __restrict rk = A.data() + k * W_row;
        size_t w0 = 0;
        while (w0 < W_row && rk[w0] == 0) ++w0;
        if (w0 == W_row) continue; // dependent row -> zero!

        int bit = __builtin_ctzll(rk[w0]);
        u32 pc = (u32)((w0 << 6) + (size_t)bit);
        u64 mask = 1ULL << bit;
        piv_row_idx.push_back((u32)k);
        piv_col.push_back(pc);
        is_piv_col[pc] = 1;

        targets.clear();
        for (size_t j = k + 1; j < C; ++j) {
            if (A[j * W_row + w0] & mask) targets.push_back((u32)j);
        }
        if (targets.empty()) continue;

        if (n_workers > 0 && targets.size() * (W_row - w0) >= 120000) {
            job_piv = rk;
            job_targets = targets.data();
            job_n_targets = targets.size();
            job_w0 = w0;
            done_cnt.store(0, std::memory_order_relaxed);
            epoch.fetch_add(1, std::memory_order_release);
            const size_t total_t = (size_t)(n_workers + 1);
            run_slice(0, job_n_targets / total_t);
            int m_spins = 0;
            while (done_cnt.load(std::memory_order_acquire) < n_workers) {
                if (++m_spins > 512) std::this_thread::yield();
            }
        } else {
            for (u32 j : targets) {
                u64* __restrict dst = A.data() + (size_t)j * W_row;
                for (size_t w = w0; w < W_row; ++w) dst[w] ^= rk[w];
            }
        }
    }

    if (n_workers > 0) {
        pool_stop = true;
        epoch.fetch_add(1, std::memory_order_release);
        for (auto& th : workers) th.join();
    }

    // Back-substitute free variables to obtain up to `max_null_vecs` linearly independent nullspace vectors!
    const size_t rank = piv_col.size();
    std::vector<u64> v(W_row, 0);
    for (size_t f = 0; f < R && res.null_vecs.size() < max_null_vecs; ++f) {
        if (is_piv_col[f]) continue;
        std::fill(v.begin(), v.end(), 0);
        v[f >> 6] |= (1ULL << (f & 63));
        for (size_t s = rank; s-- > 0;) {
            const u32 pc = piv_col[s];
            const size_t w0 = pc >> 6;
            const u64* __restrict pr = A.data() + (size_t)piv_row_idx[s] * W_row;
            u64 acc = 0;
            for (size_t w = w0; w < W_row; ++w) acc ^= (pr[w] & v[w]);
            if (__builtin_parityll(acc)) {
                v[w0] |= (1ULL << (pc & 63));
            }
        }

        // Reconstruct original row indices via symmetric difference of SGE histories!
        std::vector<u32> orig_comb;
        for (size_t w = 0; w < W_row; ++w) {
            u64 word = v[w];
            while (word) {
                int b = __builtin_ctzll(word);
                word &= (word - 1);
                size_t ar_idx = (w << 6) + (size_t)b;
                xor_sorted_u32(orig_comb, hist_orig[active_rows[ar_idx]]);
            }
        }
        if (!orig_comb.empty()) res.null_vecs.push_back(std::move(orig_comb));
    }

    res.la_s = now_sec() - t0;
    return res;
}

// =============================================================================
// 2. Multi-Limb Congruence-of-Squares Relation Store (up to 256-bit N)
//    Exact 1LP + 2LP Spanning-Forest Cycle Combiner + Mont256 + GF2SolverSGE!
// =============================================================================

struct SparseRel256 {
    U256 x_mod;
    u8 sign_bit;
    u16 exp2;
    std::vector<std::pair<u32, u16>> exps; // sorted by fb_idx (u32 supports K > 65535!)
};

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

struct RelationStore256 {
    U256 N;
    mpz_t mpN;
    Mont256 mont;
    const std::vector<u32>& odd_primes;
    u64 lp_bound;
    u64 lp2_bound;
    bool allow_2lp;
    size_t n_cols;

    std::vector<SparseRel256> fulls;
    U256 direct_factor = U256::from_u64(0);

    size_t n_direct_fulls = 0;
    size_t n_1lp_partials = 0;
    size_t n_2lp_partials = 0;
    size_t n_lp_combined = 0;

    std::unordered_set<U256, U256Hash> seen_x;

    struct ForestNode {
        u64 parent = 0;
        u32 edge_rel_idx = 0;
        u32 comp_size = 1;
    };
    std::unordered_map<u64, ForestNode> forest;
    std::vector<SparseRel256> partial_rels;

    RelationStore256(
        const mpz_t modN,
        const std::vector<u32>& primes,
        u64 lp1,
        u64 lp2 = 0,
        bool use_2lp = true
    )
        : N(U256::from_mpz(modN)),
          mont(N),
          odd_primes(primes),
          lp_bound(lp1),
          lp2_bound(lp2),
          allow_2lp(use_2lp && lp2 > lp1),
          n_cols(2 + primes.size()) {
        mpz_init_set(mpN, modN);
        forest[1] = ForestNode{0, 0, 1};
    }

    ~RelationStore256() { mpz_clear(mpN); }
    RelationStore256(const RelationStore256&) = delete;
    RelationStore256& operator=(const RelationStore256&) = delete;

    // Modular inverse of u64/U256 mod N via GMP; sets direct_factor if non-trivial gcd
    bool modinv_modN(U256& inv_out, const U256& a) {
        mpz_t ma, minv, mg;
        mpz_init(ma); mpz_init(minv); mpz_init(mg);
        a.to_mpz(ma);
        int ok = mpz_invert(minv, ma, mpN);
        if (ok) {
            inv_out = U256::from_mpz(minv);
            mpz_clear(ma); mpz_clear(minv); mpz_clear(mg);
            return true;
        }
        mpz_gcd(mg, ma, mpN);
        if (mpz_cmp_ui(mg, 1) > 0 && mpz_cmp(mg, mpN) < 0) {
            direct_factor = U256::from_mpz(mg);
        }
        mpz_clear(ma); mpz_clear(minv); mpz_clear(mg);
        return false;
    }

    bool check_gcd_u64(u64 v) {
        if (v <= 1) return false;
        u64 rem = (u64)mpz_fdiv_ui(mpN, v);
        u64 g = gcd_u64(rem, v);
        if (g > 1) {
            direct_factor = U256::from_u64(g);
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
        const U256& x_mod_in,
        u8 sign_bit,
        u16 exp2,
        std::vector<std::pair<u32, u16>>&& exps,
        u64 L1,
        u64 L2
    ) {
        if (!direct_factor.is_zero()) return true;
        U256 x_mod = x_mod_in;
        if (x_mod.cmp_ge(N)) {
            mpz_t mx; mpz_init(mx); x_mod.to_mpz(mx); mpz_mod(mx, mx, mpN);
            x_mod = U256::from_mpz(mx); mpz_clear(mx);
        }
        if (x_mod.is_zero()) return false;
        U256 nx_neg = U256::sub_raw(N, x_mod);
        U256 x_canon = (x_mod < nx_neg) ? x_mod : nx_neg;
        if (!seen_x.insert(x_canon).second) return false;

        if (L1 > 1 && L1 == L2) {
            U256 invL;
            if (!modinv_modN(invL, U256::from_u64(L1))) return !direct_factor.is_zero();
            U256 nx = mont.from_mont(mont.mul(mont.to_mont(x_mod), mont.to_mont(invL)));
            fulls.push_back(SparseRel256{nx, sign_bit, exp2, std::move(exps)});
            ++n_direct_fulls;
            return true;
        }

        if (L1 == 1 && L2 == 1) {
            fulls.push_back(SparseRel256{x_mod, sign_bit, exp2, std::move(exps)});
            ++n_direct_fulls;
            return true;
        }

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
            u32 sz_u = forest[root_u].comp_size;
            u32 sz_v = forest[root_v].comp_size;
            u32 rel_idx = (u32)partial_rels.size();
            partial_rels.push_back(SparseRel256{x_mod, sign_bit, exp2, std::move(exps)});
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
        if (cycle_len > 28) return false;

        U256 prod_x = mont.to_mont(x_mod);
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

        U256 denom = mont.r_mod;
        auto absorb_lp = [&](u64 lp) -> bool {
            if (lp <= 1) return true;
            if (check_gcd_u64(lp)) return false;
            denom = mont.mul(denom, mont.to_mont(U256::from_u64(lp)));
            return true;
        };
        for (size_t k = 0; k < iu; ++k) if (!absorb_lp(path_u[k])) return !direct_factor.is_zero();
        for (size_t k = 0; k + 1 < iv; ++k) if (!absorb_lp(path_v[k])) return !direct_factor.is_zero();

        U256 denom_std = mont.from_mont(denom);
        U256 denom_inv_std;
        if (!modinv_modN(denom_inv_std, denom_std)) return !direct_factor.is_zero();

        U256 final_x = mont.from_mont(mont.mul(prod_x, mont.to_mont(denom_inv_std)));
        fulls.push_back(SparseRel256{final_x, comb_sign, comb_exp2, std::move(comb_exps)});
        ++n_lp_combined;
        return true;
    }

    struct LAResult256 {
        bool found = false;
        std::string p_str;
        std::string q_str;
        size_t null_dim = 0;
        size_t sge_rows = 0;
        size_t sge_cols = 0;
        double la_s = 0.0;
    };

    LAResult256 solve_gf2(int n_threads = 1) const {
        double t0 = now_sec();
        LAResult256 res;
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

        auto gres = solve_gf2_sge(n_cols, sparse_rows, 48, n_threads);
        res.null_dim = gres.null_vecs.size();
        res.sge_rows = gres.active_rows_after_sge;
        res.sge_cols = gres.active_cols_after_sge;

        const size_t K = odd_primes.size();
        std::vector<u32> total_exps(K, 0);
        mpz_t mp_d, mp_g, mp_other;
        mpz_init(mp_d); mpz_init(mp_g); mpz_init(mp_other);

        for (const auto& vec : gres.null_vecs) {
            U256 X_m = mont.r_mod;
            u32 total_e2 = 0;
            std::fill(total_exps.begin(), total_exps.end(), 0);
            for (u32 r_idx : vec) {
                const auto& rel = fulls[r_idx];
                X_m = mont.mul(X_m, mont.to_mont(rel.x_mod));
                total_e2 += rel.exp2;
                for (const auto& [idx, e] : rel.exps) total_exps[idx] += e;
            }
            U256 Y_m = mont.pow_u64(mont.to_mont(U256::from_u64(2)), total_e2 >> 1);
            for (size_t idx = 0; idx < K; ++idx) {
                u32 e = total_exps[idx];
                if (e) {
                    Y_m = mont.mul(Y_m, mont.pow_u64(mont.to_mont(U256::from_u64(odd_primes[idx])), e >> 1));
                }
            }
            U256 X = mont.from_mont(X_m);
            U256 Y = mont.from_mont(Y_m);

            U256 cands[2] = {mont.sub(X, Y), mont.add(X, Y)};
            for (const U256& d : cands) {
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
