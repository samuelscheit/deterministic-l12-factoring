#pragma once

#include "factor_common.hpp"
#include "mont128.hpp"

#include <algorithm>
#include <array>
#include <atomic>
#include <cassert>
#include <cstdint>
#include <cstring>
#include <thread>
#include <utility>
#include <vector>

namespace open3 {

// =============================================================================
// Exact 64-Bit Word-Packed Montgomery (1995) Sparse Block Lanczos over GF(2)
// =============================================================================
// Solves B * x = 0 over GF(2) for sparse M x N binary matrix B (M = n_cols of
// relations, N = n_rows = number of relations). Each relation j in [0, N) is
// column j of B.
//
// Highlights:
//  - O(nnz + M + N) memory via dual CSR(B) + CSR(B^T) for lock-free parallel
//    matvecs (1T and multi-thread outputs are 100% bit-identical!).
//  - Deterministic invertible unit-lower-triangular row-mixer L1 so
//    A = B^T (L1^T L1) B is symmetric with ker(L1 B) == ker(B) and NEVER
//    suffers duplicate-row or self-orthogonal cancellation in B^T B.
//  - Exact Schur-complement 1x1 + 2x2 symmetric pivoting (Bunch-Kaufman over
//    GF(2)) for maximal nonsingular principal submatrix S_i and symmetric
//    generalized inverse W_i^{inv}.
//  - 8-bit byte-lookup-table accelerated X^T Y and X * C (L1-hot, branchless).
//  - Exact 128-column right-nullspace extraction on B * [X ^ Y | V_m] = 0 with
//    bit-exact verification B * z == 0 on every returned vector.
// =============================================================================

namespace bl_detail {

using Mat64 = std::array<u64, 64>;

inline u64 splitmix64(u64 x) {
    x += 0x9e3779b97f4a7c15ULL;
    x = (x ^ (x >> 30)) * 0xbf58476d1ce4e5b9ULL;
    x = (x ^ (x >> 27)) * 0x94d049bb133111ebULL;
    return x ^ (x >> 31);
}

inline Mat64 mat64_zero() {
    Mat64 z{};
    return z;
}

inline Mat64 mat64_identity() {
    Mat64 id{};
    for (int r = 0; r < 64; ++r) id[r] = 1ULL << r;
    return id;
}

inline Mat64 mat64_add(const Mat64& A, const Mat64& B) {
    Mat64 C;
    for (int r = 0; r < 64; ++r) C[r] = A[r] ^ B[r];
    return C;
}

inline Mat64 mat64_mul_diag_right(const Mat64& A, u64 mask) {
    Mat64 C;
    for (int r = 0; r < 64; ++r) C[r] = A[r] & mask;
    return C;
}

inline Mat64 mat64_mul_diag_left(u64 mask, const Mat64& A) {
    Mat64 C;
    for (int r = 0; r < 64; ++r) C[r] = ((mask >> r) & 1ULL) ? A[r] : 0ULL;
    return C;
}

inline Mat64 mat64_mul(const Mat64& A, const Mat64& B) {
    u64 tbl[8][256];
    for (int b = 0; b < 8; ++b) {
        tbl[b][0] = 0;
        for (int bit = 0; bit < 8; ++bit) {
            u64 row = B[b * 8 + bit];
            int step = 1 << bit;
            for (int k = 0; k < step; ++k) tbl[b][step + k] = tbl[b][k] ^ row;
        }
    }
    Mat64 C;
    for (int r = 0; r < 64; ++r) {
        u64 x = A[r];
        C[r] = tbl[0][x & 0xFF] ^ tbl[1][(x >> 8) & 0xFF]
             ^ tbl[2][(x >> 16) & 0xFF] ^ tbl[3][(x >> 24) & 0xFF]
             ^ tbl[4][(x >> 32) & 0xFF] ^ tbl[5][(x >> 40) & 0xFF]
             ^ tbl[6][(x >> 48) & 0xFF] ^ tbl[7][(x >> 56) & 0xFF];
    }
    return C;
}

// Compute M = X^T * Y in GF(2)^{64 x 64}, where X, Y have length n.
// Row a of M has bit b = XOR_{i=0..n-1} X_{i,a} * Y_{i,b}.
inline Mat64 vec_inner_prod(const u64* __restrict X, const u64* __restrict Y, size_t n) {
    u64 acc[8][256];
    std::memset(acc, 0, sizeof(acc));
    for (size_t i = 0; i < n; ++i) {
        u64 x = X[i];
        u64 y = Y[i];
        acc[0][x & 0xFF] ^= y;
        acc[1][(x >> 8) & 0xFF] ^= y;
        acc[2][(x >> 16) & 0xFF] ^= y;
        acc[3][(x >> 24) & 0xFF] ^= y;
        acc[4][(x >> 32) & 0xFF] ^= y;
        acc[5][(x >> 40) & 0xFF] ^= y;
        acc[6][(x >> 48) & 0xFF] ^= y;
        acc[7][(x >> 56) & 0xFF] ^= y;
    }
    Mat64 M{};
    for (int b = 0; b < 8; ++b) {
        for (int v = 1; v < 256; ++v) {
            u64 w = acc[b][v];
            if (!w) continue;
            int m = v;
            while (m) {
                int bit = __builtin_ctz(m);
                m &= m - 1;
                M[b * 8 + bit] ^= w;
            }
        }
    }
    return M;
}

// Compute Z[i] ^= (X * C)[i] for i = 0..n-1.
inline void vec_mul_mat64_xor(u64* __restrict Z, const u64* __restrict X, const Mat64& C, size_t n) {
    bool zero = true;
    for (int r = 0; r < 64; ++r) {
        if (C[r] != 0) { zero = false; break; }
    }
    if (zero) return;

    u64 tbl[8][256];
    for (int b = 0; b < 8; ++b) {
        tbl[b][0] = 0;
        for (int bit = 0; bit < 8; ++bit) {
            u64 row = C[b * 8 + bit];
            int step = 1 << bit;
            for (int k = 0; k < step; ++k) tbl[b][step + k] = tbl[b][k] ^ row;
        }
    }
    for (size_t i = 0; i < n; ++i) {
        u64 x = X[i];
        Z[i] ^= tbl[0][x & 0xFF] ^ tbl[1][(x >> 8) & 0xFF]
              ^ tbl[2][(x >> 16) & 0xFF] ^ tbl[3][(x >> 24) & 0xFF]
              ^ tbl[4][(x >> 32) & 0xFF] ^ tbl[5][(x >> 40) & 0xFF]
              ^ tbl[6][(x >> 48) & 0xFF] ^ tbl[7][(x >> 56) & 0xFF];
    }
}

// Exact Schur-complement 1x1 + 2x2 symmetric pivoting over GF(2):
// Finds a maximal subset S (size == rank(T)), prioritizing indices NOT in S_prev first,
// such that T_{S,S} is invertible, and computes W_inv = (T_{S,S})^{-1} on S x S (0 outside).
// Satisfies: W_inv^T == W_inv, T * W_inv * T == T, W_inv * T * W_inv == W_inv, W_inv * T * S == S.
inline int find_nonsingular_sub(const Mat64& T, u64 S_prev, Mat64& W_inv_out, u64& S_out) {
    int order[64];
    int pos = 0;
    for (int c = 0; c < 64; ++c) {
        if (((S_prev >> c) & 1ULL) == 0) order[pos++] = c;
    }
    for (int c = 0; c < 64; ++c) {
        if (((S_prev >> c) & 1ULL) != 0) order[pos++] = c;
    }

    Mat64 M = T;
    u64 S_mask = 0;
    u64 done_mask = 0;

    for (int idx = 0; idx < 64; ++idx) {
        int u = order[idx];
        if ((done_mask >> u) & 1ULL) continue;
        u64 mu = M[u];
        if (mu == 0) {
            done_mask |= (1ULL << u);
            continue;
        }
        if ((mu >> u) & 1ULL) {
            // 1x1 symmetric pivot at u
            S_mask |= (1ULL << u);
            done_mask |= (1ULL << u);
            u64 rem = mu;
            while (rem) {
                int r = __builtin_ctzll(rem);
                rem &= rem - 1;
                M[r] ^= mu;
            }
        } else {
            // 2x2 symmetric pivot (u, v) with M[u, u] = 0, M[u, v] = 1
            int v = -1;
            for (int j = idx + 1; j < 64; ++j) {
                int cand = order[j];
                if (!((done_mask >> cand) & 1ULL) && ((mu >> cand) & 1ULL)) {
                    v = cand;
                    break;
                }
            }
            if (v < 0) {
                done_mask |= (1ULL << u);
                continue;
            }
            S_mask |= (1ULL << u) | (1ULL << v);
            done_mask |= (1ULL << u) | (1ULL << v);
            u64 mv = M[v];
            bool mvv = ((mv >> v) & 1ULL) != 0;
            u64 both = mu | mv;
            while (both) {
                int r = __builtin_ctzll(both);
                both &= both - 1;
                u64 delta = 0;
                if ((mu >> r) & 1ULL) {
                    delta ^= mv;
                    if (mvv) delta ^= mu;
                }
                if ((mv >> r) & 1ULL) {
                    delta ^= mu;
                }
                M[r] ^= delta;
            }
        }
    }

    S_out = S_mask;
    W_inv_out = mat64_zero();
    if (S_mask == 0) return 0;

    // Exact Gauss-Jordan inversion of T_{S, S}
    Mat64 A{};
    Mat64 Inv{};
    u64 sc = S_mask;
    while (sc) {
        int r = __builtin_ctzll(sc);
        sc &= sc - 1;
        A[r] = T[r] & S_mask;
        Inv[r] = 1ULL << r;
    }

    u64 rem_cols = S_mask;
    while (rem_cols) {
        int c = __builtin_ctzll(rem_cols);
        rem_cols &= rem_cols - 1;
        // Find pivot row r >= c in S_mask with bit c set
        int piv = -1;
        u64 scan = S_mask & (~0ULL << c);
        while (scan) {
            int r = __builtin_ctzll(scan);
            scan &= scan - 1;
            if ((A[r] >> c) & 1ULL) { piv = r; break; }
        }
        assert(piv >= 0);
        if (piv != c) {
            std::swap(A[piv], A[c]);
            std::swap(Inv[piv], Inv[c]);
        }
        u64 ac = A[c];
        u64 ic = Inv[c];
        u64 all_r = S_mask;
        while (all_r) {
            int r = __builtin_ctzll(all_r);
            all_r &= all_r - 1;
            if (r != c && ((A[r] >> c) & 1ULL)) {
                A[r] ^= ac;
                Inv[r] ^= ic;
            }
        }
    }

    W_inv_out = Inv;
    return __builtin_popcountll(S_mask);
}

// Sparse M x N binary matrix stored in both CSR(B) and CSR(B^T) for lock-free
// deterministic parallel B*v and B^T*w.
struct SparseBinaryMatrix {
    size_t M = 0; // rows of B (columns of relation matrix)
    size_t N = 0; // cols of B (rows / relations)
    size_t nnz = 0;
    std::vector<u32> row_ptr; // size M + 1
    std::vector<u32> row_idx; // size nnz, entries in [0, N)
    std::vector<u32> col_ptr; // size N + 1
    std::vector<u32> col_idx; // size nnz, entries in [0, M)

    static SparseBinaryMatrix from_columns(size_t n_rows_B, const std::vector<std::vector<u32>>& cols_B) {
        SparseBinaryMatrix S;
        S.M = n_rows_B;
        S.N = cols_B.size();
        std::vector<u32> rdeg(S.M, 0);
        S.col_ptr.resize(S.N + 1, 0);
        size_t total = 0;
        for (size_t j = 0; j < S.N; ++j) {
            S.col_ptr[j] = (u32)total;
            for (u32 r : cols_B[j]) {
                assert(r < S.M);
                ++rdeg[r];
                ++total;
            }
        }
        S.col_ptr[S.N] = (u32)total;
        S.nnz = total;
        S.col_idx.resize(total);
        size_t p = 0;
        for (size_t j = 0; j < S.N; ++j) {
            for (u32 r : cols_B[j]) S.col_idx[p++] = r;
        }

        S.row_ptr.resize(S.M + 1, 0);
        for (size_t r = 0; r < S.M; ++r) S.row_ptr[r + 1] = S.row_ptr[r] + rdeg[r];
        S.row_idx.resize(total);
        std::vector<u32> cur(S.row_ptr.begin(), S.row_ptr.begin() + (ptrdiff_t)S.M);
        for (size_t j = 0; j < S.N; ++j) {
            for (u32 r : cols_B[j]) S.row_idx[cur[r]++] = (u32)j;
        }
        return S;
    }

    void mul_B_range(const u64* __restrict v, u64* __restrict out, size_t r_beg, size_t r_end) const {
        const u32* __restrict rp = row_ptr.data();
        const u32* __restrict ri = row_idx.data();
        for (size_t r = r_beg; r < r_end; ++r) {
            u64 acc = 0;
            u32 b = rp[r], e = rp[r + 1];
            for (u32 k = b; k < e; ++k) acc ^= v[ri[k]];
            out[r] = acc;
        }
    }

    void mul_BT_range(const u64* __restrict w, u64* __restrict out, size_t j_beg, size_t j_end) const {
        const u32* __restrict cp = col_ptr.data();
        const u32* __restrict ci = col_idx.data();
        for (size_t j = j_beg; j < j_end; ++j) {
            u64 acc = 0;
            u32 b = cp[j], e = cp[j + 1];
            for (u32 k = b; k < e; ++k) acc ^= w[ci[k]];
            out[j] = acc;
        }
    }

    // Verify B * x == 0 for a single binary vector represented as sorted column indices.
    bool verify_nullvec(const std::vector<u32>& cols) const {
        if (cols.empty()) return false;
        std::vector<u8> parity(M, 0);
        for (u32 j : cols) {
            if (j >= N) return false;
            for (u32 k = col_ptr[j]; k < col_ptr[j + 1]; ++k) {
                parity[col_idx[k]] ^= 1;
            }
        }
        for (u8 b : parity) {
            if (b != 0) return false;
        }
        return true;
    }
};

// Lightweight persistent worker pool (capped cleanly at <= 4 threads) for
// deterministic parallel B*v, B^T*w, X^T*Y, and X*C inside Block Lanczos.
struct MatvecPool {
    enum class Op : u8 { MUL_B, MUL_BT, INNER_PROD, MUL_MAT64 };

    int n_threads = 1;
    int n_workers = 0;
    const SparseBinaryMatrix* mat = nullptr;
    std::vector<std::thread> workers;
    std::atomic<u64> epoch{0};
    std::atomic<int> done{0};
    bool stop = false;
    Op op = Op::MUL_B;
    const u64* src = nullptr;
    const u64* src2 = nullptr;
    u64* dst = nullptr;
    size_t vec_n = 0;
    const Mat64* mat_c = nullptr;
    u64 mat_tbl[8][256];
    std::array<Mat64, 4> partial_ip{};

    static inline void cpu_relax() {
#if defined(__aarch64__) || defined(__arm64__)
        asm volatile("yield" ::: "memory");
#elif defined(__x86_64__)
        asm volatile("pause" ::: "memory");
#endif
    }

    static void build_byte_tbl(const Mat64& C, u64 tbl[8][256]) {
        for (int b = 0; b < 8; ++b) {
            tbl[b][0] = 0;
            for (int bit = 0; bit < 8; ++bit) {
                u64 row = C[b * 8 + bit];
                int step = 1 << bit;
                for (int k = 0; k < step; ++k) tbl[b][step + k] = tbl[b][k] ^ row;
            }
        }
    }

    static void run_mul_tbl_range(u64* __restrict Z, const u64* __restrict X, const u64 tbl[8][256], size_t beg, size_t end) {
        for (size_t i = beg; i < end; ++i) {
            u64 x = X[i];
            Z[i] ^= tbl[0][x & 0xFF] ^ tbl[1][(x >> 8) & 0xFF]
                  ^ tbl[2][(x >> 16) & 0xFF] ^ tbl[3][(x >> 24) & 0xFF]
                  ^ tbl[4][(x >> 32) & 0xFF] ^ tbl[5][(x >> 40) & 0xFF]
                  ^ tbl[6][(x >> 48) & 0xFF] ^ tbl[7][(x >> 56) & 0xFF];
        }
    }

    MatvecPool(const SparseBinaryMatrix& m, int req_threads) : mat(&m) {
        n_threads = std::clamp(req_threads, 1, 4);
        if (n_threads > 1 && m.nnz >= 400000 && m.M >= 2048 && m.N >= 2048) {
            n_workers = n_threads - 1;
            workers.reserve((size_t)n_workers);
            for (int tid = 0; tid < n_workers; ++tid) {
                workers.emplace_back([this, tid]() {
                    u64 my_epoch = 0;
                    const size_t total = (size_t)(n_workers + 1);
                    const size_t t_idx = (size_t)(tid + 1);
                    while (true) {
                        int spins = 0;
                        while (epoch.load(std::memory_order_acquire) == my_epoch) {
                            if (++spins < 4096) cpu_relax();
                            else std::this_thread::yield();
                        }
                        my_epoch = epoch.load(std::memory_order_acquire);
                        if (stop) break;
                        if (op == Op::MUL_B) {
                            size_t beg = (mat->M * t_idx) / total;
                            size_t end = (mat->M * (t_idx + 1)) / total;
                            mat->mul_B_range(src, dst, beg, end);
                        } else if (op == Op::MUL_BT) {
                            size_t beg = (mat->N * t_idx) / total;
                            size_t end = (mat->N * (t_idx + 1)) / total;
                            mat->mul_BT_range(src, dst, beg, end);
                        } else if (op == Op::INNER_PROD) {
                            size_t beg = (vec_n * t_idx) / total;
                            size_t end = (vec_n * (t_idx + 1)) / total;
                            partial_ip[t_idx] = vec_inner_prod(src + beg, src2 + beg, end - beg);
                        } else {
                            size_t beg = (vec_n * t_idx) / total;
                            size_t end = (vec_n * (t_idx + 1)) / total;
                            run_mul_tbl_range(dst, src, mat_tbl, beg, end);
                        }
                        done.fetch_add(1, std::memory_order_release);
                    }
                });
            }
        }
    }

    ~MatvecPool() {
        if (n_workers > 0) {
            stop = true;
            epoch.fetch_add(1, std::memory_order_release);
            for (auto& th : workers) th.join();
        }
    }
    MatvecPool(const MatvecPool&) = delete;
    MatvecPool& operator=(const MatvecPool&) = delete;

    void wait_workers() {
        int spins = 0;
        while (done.load(std::memory_order_acquire) < n_workers) {
            if (++spins < 4096) cpu_relax();
            else std::this_thread::yield();
        }
    }

    void mul_B(const u64* v, u64* out) {
        if (n_workers == 0) {
            mat->mul_B_range(v, out, 0, mat->M);
            return;
        }
        op = Op::MUL_B;
        src = v;
        dst = out;
        done.store(0, std::memory_order_relaxed);
        epoch.fetch_add(1, std::memory_order_release);
        mat->mul_B_range(v, out, 0, mat->M / (size_t)(n_workers + 1));
        wait_workers();
    }

    void mul_BT(const u64* w, u64* out) {
        if (n_workers == 0) {
            mat->mul_BT_range(w, out, 0, mat->N);
            return;
        }
        op = Op::MUL_BT;
        src = w;
        dst = out;
        done.store(0, std::memory_order_relaxed);
        epoch.fetch_add(1, std::memory_order_release);
        mat->mul_BT_range(w, out, 0, mat->N / (size_t)(n_workers + 1));
        wait_workers();
    }

    Mat64 inner_prod(const u64* X, const u64* Y, size_t n) {
        if (n_workers == 0 || n < 16384) return vec_inner_prod(X, Y, n);
        op = Op::INNER_PROD;
        src = X;
        src2 = Y;
        vec_n = n;
        done.store(0, std::memory_order_relaxed);
        epoch.fetch_add(1, std::memory_order_release);
        size_t total = (size_t)(n_workers + 1);
        Mat64 acc = vec_inner_prod(X, Y, n / total);
        wait_workers();
        for (size_t t = 1; t < total; ++t) {
            for (int r = 0; r < 64; ++r) acc[r] ^= partial_ip[t][r];
        }
        return acc;
    }

    void mul_mat64_xor(u64* Z, const u64* X, const Mat64& C, size_t n) {
        bool zero = true;
        for (int r = 0; r < 64; ++r) { if (C[r] != 0) { zero = false; break; } }
        if (zero) return;
        if (n_workers == 0 || n < 16384) {
            vec_mul_mat64_xor(Z, X, C, n);
            return;
        }
        build_byte_tbl(C, mat_tbl);
        op = Op::MUL_MAT64;
        src = X;
        dst = Z;
        vec_n = n;
        done.store(0, std::memory_order_relaxed);
        epoch.fetch_add(1, std::memory_order_release);
        size_t total = (size_t)(n_workers + 1);
        run_mul_tbl_range(Z, X, mat_tbl, 0, n / total);
        wait_workers();
    }
};

// Extract all exact right-nullspace vectors of B * Z = 0, where Z = [Z0 | Z1] is
// N x 128 (Z0, Z1 each length N of u64), returning linearly independent nonzero
// column-index subsets of [0, N) verified bit-for-bit against B * z == 0.
inline void extract_nullspace_from_128(
    const SparseBinaryMatrix& B,
    MatvecPool& pool,
    const std::vector<u64>& Z0,
    const std::vector<u64>& Z1,
    size_t max_null_vecs,
    std::vector<std::vector<u32>>& out_vecs
) {
    const size_t M = B.M;
    const size_t N = B.N;
    std::vector<u64> U0(M, 0), U1(M, 0);
    pool.mul_B(Z0.data(), U0.data());
    pool.mul_B(Z1.data(), U1.data());

    // Reduce M x 128 matrix U = [U0 | U1] to echelon form (at most 128 pivots!)
    u128 piv_row[128];
    bool has_piv[128];
    std::memset(piv_row, 0, sizeof(piv_row));
    std::memset(has_piv, 0, sizeof(has_piv));

    for (size_t r = 0; r < M; ++r) {
        u128 row = ((u128)U1[r] << 64) | U0[r];
        while (row != 0) {
            int col = ctz_u128(row);
            if (!has_piv[col]) {
                piv_row[col] = row;
                has_piv[col] = true;
                break;
            }
            row ^= piv_row[col];
        }
    }

    // Back-reduce pivot rows to RREF
    for (int col = 127; col >= 0; --col) {
        if (!has_piv[col]) continue;
        u128 pr = piv_row[col];
        for (int r = 0; r < col; ++r) {
            if (has_piv[r] && ((piv_row[r] >> col) & 1)) {
                piv_row[r] ^= pr;
            }
        }
    }

    // Build basis of ker(U) in GF(2)^128: one vector c per free column f!
    std::vector<u128> c_vecs;
    c_vecs.reserve(128);
    for (int f = 0; f < 128; ++f) {
        if (has_piv[f]) continue;
        u128 c = (u128)1 << f;
        for (int p = 0; p < 128; ++p) {
            if (has_piv[p] && ((piv_row[p] >> f) & 1)) {
                c |= ((u128)1 << p);
            }
        }
        c_vecs.push_back(c);
    }
    if (c_vecs.empty()) return;

    // Also filter out c where Z * c == 0, AND keep only linearly independent Z * c!
    // Use incremental echelon basis over the candidate vectors (at most 128 vectors -> tiny!).
    const size_t n_cand = c_vecs.size();
    std::vector<std::vector<u32>> cand_lists;
    cand_lists.reserve(n_cand);

    // Compute all Z * c in two 64-wide passes (or directly per c using parity!)
    for (size_t k = 0; k < n_cand; ++k) {
        u64 c0 = (u64)c_vecs[k];
        u64 c1 = (u64)(c_vecs[k] >> 64);
        std::vector<u32> vec;
        for (size_t j = 0; j < N; ++j) {
            u64 bits = (Z0[j] & c0) ^ (Z1[j] & c1);
            if (__builtin_parityll(bits)) vec.push_back((u32)j);
        }
        if (!vec.empty()) cand_lists.push_back(std::move(vec));
    }

    // Deduplicate & verify linear independence of returned vectors via pivot on lowest index
    auto sym_diff = [](std::vector<u32>& a, const std::vector<u32>& b) {
        std::vector<u32> out;
        out.reserve(a.size() + b.size());
        size_t i = 0, j = 0;
        while (i < a.size() && j < b.size()) {
            if (a[i] < b[j]) out.push_back(a[i++]);
            else if (a[i] > b[j]) out.push_back(b[j++]);
            else { ++i; ++j; }
        }
        while (i < a.size()) out.push_back(a[i++]);
        while (j < b.size()) out.push_back(b[j++]);
        a.swap(out);
    };

    std::vector<std::pair<u32, std::vector<u32>>> basis;
    basis.reserve(max_null_vecs);
    for (const auto& ev : out_vecs) {
        std::vector<u32> red = ev;
        for (const auto& [pc, bv] : basis) {
            if (std::binary_search(red.begin(), red.end(), pc)) sym_diff(red, bv);
        }
        if (!red.empty()) basis.push_back({red[0], std::move(red)});
    }

    for (auto& orig : cand_lists) {
        if (out_vecs.size() >= max_null_vecs) break;
        std::vector<u32> red = orig;
        for (const auto& [pc, bv] : basis) {
            if (std::binary_search(red.begin(), red.end(), pc)) sym_diff(red, bv);
        }
        if (!red.empty()) {
            assert(B.verify_nullvec(orig));
            basis.push_back({red[0], std::move(red)});
            out_vecs.push_back(std::move(orig));
        }
    }
}

} // namespace bl_detail

// =============================================================================
// Public Sparse Block Lanczos Result & Solver
// =============================================================================

struct BlockLanczosResult {
    std::vector<std::vector<u32>> null_vecs; // sorted column indices j in [0, N) with B * x == 0
    size_t iterations = 0;
    size_t attempts = 0;
    double elapsed_s = 0.0;
};

// Direct Montgomery (1995) Sparse Block Lanczos on M x N matrix B (given as N sparse columns).
// Works for arbitrary M, N (including duplicate rows and rank-deficient matrices!).
inline BlockLanczosResult solve_block_lanczos_gf2(
    size_t M,
    const std::vector<std::vector<u32>>& cols_B,
    size_t max_null_vecs = 64,
    int n_threads = 1,
    int max_attempts = 4
) {
    using namespace bl_detail;
    double t0 = now_sec();
    BlockLanczosResult res;
    const size_t N = cols_B.size();
    if (N == 0) {
        res.elapsed_s = now_sec() - t0;
        return res;
    }

    // Immediate zero columns (trivial single-element nullspace vectors)
    std::vector<u32> nz_map;
    nz_map.reserve(N);
    std::vector<std::vector<u32>> nz_cols;
    nz_cols.reserve(N);
    for (size_t j = 0; j < N; ++j) {
        if (cols_B[j].empty()) {
            if (res.null_vecs.size() < max_null_vecs) res.null_vecs.push_back({(u32)j});
        } else {
            nz_map.push_back((u32)j);
            nz_cols.push_back(cols_B[j]);
        }
    }
    if (res.null_vecs.size() >= max_null_vecs || nz_cols.empty() || M == 0) {
        if (M == 0) {
            for (size_t j = 0; j < nz_cols.size() && res.null_vecs.size() < max_null_vecs; ++j) {
                res.null_vecs.push_back({nz_map[j]});
            }
        }
        res.elapsed_s = now_sec() - t0;
        return res;
    }

    SparseBinaryMatrix B = SparseBinaryMatrix::from_columns(M, nz_cols);
    const size_t N_act = B.N;
    MatvecPool pool(B, n_threads);

    std::vector<u32> tap1(M, 0), tap2(M, 0);
    std::vector<u64> w_buf(M, 0), y_buf(M, 0), z_buf(M, 0);
    std::vector<u64> Y(N_act, 0), X(N_act, 0), V0(N_act, 0);
    std::vector<u64> V(N_act, 0), V_prev(N_act, 0), V_prev2(N_act, 0), AV(N_act, 0), V_next(N_act, 0);

    std::vector<std::vector<u32>> local_vecs;
    local_vecs.reserve(max_null_vecs);

    for (int attempt = 0; attempt < max_attempts && local_vecs.size() < max_null_vecs; ++attempt) {
        ++res.attempts;

        // Build deterministic unit-lower-triangular row-mixer L1 (det = 1 over GF(2))
        for (size_t i = 2; i < M; ++i) {
            u64 h = splitmix64((u64)i * 0x9e3779b97f4a7c15ULL ^ ((u64)(attempt + 1) * 0xbf58476d1ce4e5b9ULL));
            u32 t1 = (u32)(h % i);
            u32 t2 = (u32)((h >> 32) % (i - 1));
            if (t2 >= t1) ++t2;
            tap1[i] = t1;
            tap2[i] = t2;
        }

        // Apply symmetric operator A = B^T * (L1^T * L1) * B
        auto apply_A = [&](const std::vector<u64>& in, std::vector<u64>& out) {
            pool.mul_B(in.data(), w_buf.data());
            // y = L1 * w
            y_buf[0] = w_buf[0];
            if (M > 1) y_buf[1] = w_buf[1] ^ w_buf[0];
            for (size_t i = 2; i < M; ++i) {
                y_buf[i] = w_buf[i] ^ w_buf[tap1[i]] ^ w_buf[tap2[i]];
            }
            // z = L1^T * y
            std::memcpy(z_buf.data(), y_buf.data(), M * sizeof(u64));
            if (M > 1) z_buf[0] ^= y_buf[1];
            for (size_t i = 2; i < M; ++i) {
                u64 yi = y_buf[i];
                z_buf[tap1[i]] ^= yi;
                z_buf[tap2[i]] ^= yi;
            }
            pool.mul_BT(z_buf.data(), out.data());
        };

        // Deterministic starting block Y in GF(2)^{N_act x 64}
        u64 seed_base = 0x243f6a8885a308d3ULL ^ ((u64)attempt * 0x13198a2e03707344ULL);
        for (size_t j = 0; j < N_act; ++j) {
            Y[j] = splitmix64(seed_base + (u64)j * 0xa4093822299f31d0ULL);
        }

        apply_A(Y, V0);
        V = V0;
        std::fill(X.begin(), X.end(), 0);
        std::fill(V_prev.begin(), V_prev.end(), 0);
        std::fill(V_prev2.begin(), V_prev2.end(), 0);

        u64 S_prev = ~0ULL;
        Mat64 W_inv_prev = mat64_zero();
        Mat64 W_inv_prev2 = mat64_zero();

        const size_t max_iters = std::min(M, N_act) / 32 + 256;
        for (size_t iter = 0; iter < max_iters; ++iter) {
            apply_A(V, AV);
            Mat64 T = pool.inner_prod(V.data(), AV.data(), N_act);

            Mat64 W_inv;
            u64 S_cur = 0;
            int rank_T = find_nonsingular_sub(T, S_prev, W_inv, S_cur);
            if (rank_T == 0) break;
            ++res.iterations;

            // Update X ^= V * W_inv * (V^T * V0)
            Mat64 VtV0 = pool.inner_prod(V.data(), V0.data(), N_act);
            Mat64 X_coeff = mat64_mul(W_inv, VtV0);
            pool.mul_mat64_xor(X.data(), V.data(), X_coeff, N_act);

            // Montgomery termination check: every column unselected in S_prev MUST be selected in S_cur.
            if ((S_prev | S_cur) != ~0ULL) break;

            // T2 = V^T A^2 V = (AV)^T (AV)
            Mat64 T2 = pool.inner_prod(AV.data(), AV.data(), N_act);

            // D = I ^ W_inv * (T2 * S_cur ^ T)
            Mat64 T2S = mat64_mul_diag_right(T2, S_cur);
            Mat64 D = mat64_add(mat64_identity(), mat64_mul(W_inv, mat64_add(T2S, T)));

            // E = W_inv_prev * T * S_cur
            Mat64 TS = mat64_mul_diag_right(T, S_cur);
            Mat64 E = mat64_mul(W_inv_prev, TS);

            // F = W_inv_prev2 * (I - S_prev) * T * S_cur
            Mat64 F = mat64_zero();
            if (~S_prev != 0ULL) {
                F = mat64_mul(W_inv_prev2, mat64_mul_diag_left(~S_prev, TS));
            }

            // V_next = (AV) * S_cur ^ V * D ^ V_prev * E ^ V_prev2 * F
            for (size_t j = 0; j < N_act; ++j) V_next[j] = AV[j] & S_cur;
            pool.mul_mat64_xor(V_next.data(), V.data(), D, N_act);
            if (iter >= 1) pool.mul_mat64_xor(V_next.data(), V_prev.data(), E, N_act);
            if (iter >= 2 && (~S_prev != 0ULL)) pool.mul_mat64_xor(V_next.data(), V_prev2.data(), F, N_act);

            V_prev2.swap(V_prev);
            V_prev.swap(V);
            V.swap(V_next);
            W_inv_prev2 = W_inv_prev;
            W_inv_prev = W_inv;
            S_prev = S_cur;
        }

        // Candidate subspace Z = [X ^ Y | V] (N_act x 128)
        for (size_t j = 0; j < N_act; ++j) X[j] ^= Y[j];
        size_t before = local_vecs.size();
        extract_nullspace_from_128(B, pool, X, V, max_null_vecs, local_vecs);

        // Stop once we have plenty of vectors or saturated the true nullspace
        size_t min_target = std::min<size_t>(max_null_vecs, (N_act > M) ? std::min<size_t>(N_act - M, 16) : 16);
        if (local_vecs.size() >= max_null_vecs) break;
        if (local_vecs.size() >= min_target && local_vecs.size() > before) break;
        if (attempt > 0 && local_vecs.size() == before && !local_vecs.empty()) break;
    }

    // Remap back to original column indices
    for (auto& lv : local_vecs) {
        if (res.null_vecs.size() >= max_null_vecs) break;
        for (u32& idx : lv) idx = nz_map[idx];
        std::sort(lv.begin(), lv.end());
        res.null_vecs.push_back(std::move(lv));
    }

    res.elapsed_s = now_sec() - t0;
    return res;
}

// =============================================================================
// Unified SGE + Block Lanczos (with Dense Fallback for < 512 cols)
// =============================================================================

struct GF2SolveResult {
    std::vector<std::vector<u32>> null_vecs; // sorted original row indices
    size_t active_rows_after_sge = 0;
    size_t active_cols_after_sge = 0;
    size_t sge_nnz = 0;
    size_t bl_iters = 0;
    size_t bl_attempts = 0;
    bool used_block_lanczos = false;
    double sge_s = 0.0;
    double bl_s = 0.0;
    double la_s = 0.0;
};

inline void xor_sorted_u32_bl(std::vector<u32>& dst, const std::vector<u32>& src) {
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

// Reconstruct original row indices from active_rows subset in O(n_orig + total_hist_len) time!
inline std::vector<u32> reconstruct_orig_comb(
    const std::vector<u32>& act_subset,
    const std::vector<u32>& active_rows,
    const std::vector<std::vector<u32>>& hist_orig,
    std::vector<u8>& scratch_par
) {
    std::vector<u32> touched;
    touched.reserve(act_subset.size() * 2);
    for (u32 ar : act_subset) {
        for (u32 orig_r : hist_orig[active_rows[ar]]) {
            if (scratch_par[orig_r] == 0) touched.push_back(orig_r);
            scratch_par[orig_r] ^= 1;
        }
    }
    std::vector<u32> out;
    out.reserve(touched.size());
    for (u32 orig_r : touched) {
        if (scratch_par[orig_r]) {
            out.push_back(orig_r);
            scratch_par[orig_r] = 0;
        }
    }
    std::sort(out.begin(), out.end());
    return out;
}

inline GF2SolveResult solve_gf2_sparse(
    size_t n_cols,
    const std::vector<std::vector<u32>>& sparse_rows,
    size_t max_null_vecs = 48,
    int n_threads = 1,
    bool force_dense = false
) {
    double t0 = now_sec();
    GF2SolveResult res;
    const size_t n_orig = sparse_rows.size();
    if (n_orig == 0) {
        res.la_s = now_sec() - t0;
        return res;
    }
    n_threads = std::clamp(n_threads, 1, 4);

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

    // Light SGE (singleton cascade + low-fill-in weight-2 and very-light weight-3 merges)
    // Shrinks matrix ~2x while keeping nnz sparse for Block Lanczos!
    if (n_cols > 256) {
        const u32 dense_protect = (u32)std::min<size_t>(n_cols / 10, 160);
        const size_t max_w2_len = force_dense ? 200 : 200;
        const size_t max_w3_piv = force_dense ? 20 : 8;
        const size_t max_w3_len = force_dense ? 120 : 64;

        std::vector<u32> col_deg(n_cols, 0);
        std::vector<u32> col_xor_r(n_cols, 0);
        std::vector<u32> w_rows_0(n_cols), w_rows_1(n_cols), w_rows_2(n_cols);
        std::vector<u8> w_cnt(n_cols);
        std::vector<u8> touched(n_orig);

        for (int pass = 0; pass < 20; ++pass) {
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

            // 2. Collect weight-2 and weight-3 sparse columns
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

            for (size_t c = n_cols; c-- > dense_protect;) {
                if (col_deg[c] != 2 || w_cnt[c] != 2) continue;
                u32 r1 = w_rows_0[c], r2 = w_rows_1[c];
                if (r1 == r2 || !alive[r1] || !alive[r2] || touched[r1] || touched[r2]) continue;
                if (rows[r1].size() + rows[r2].size() > max_w2_len) continue;
                if (rows[r1].size() > rows[r2].size()) std::swap(r1, r2);
                xor_sorted_u32_bl(rows[r2], rows[r1]);
                xor_sorted_u32_bl(hist_orig[r2], hist_orig[r1]);
                alive[r1] = 0;
                touched[r1] = touched[r2] = 1;
                ++merged;
                if (rows[r2].empty()) {
                    if (res.null_vecs.size() < max_null_vecs) res.null_vecs.push_back(hist_orig[r2]);
                    alive[r2] = 0;
                }
            }

            for (size_t c = n_cols; c-- > dense_protect;) {
                if (col_deg[c] != 3 || w_cnt[c] != 3) continue;
                u32 r0 = w_rows_0[c], r1 = w_rows_1[c], r2 = w_rows_2[c];
                if (!alive[r0] || !alive[r1] || !alive[r2]) continue;
                if (touched[r0] || touched[r1] || touched[r2]) continue;
                if (rows[r1].size() < rows[r0].size()) std::swap(r0, r1);
                if (rows[r2].size() < rows[r0].size()) std::swap(r0, r2);
                if (rows[r0].size() > max_w3_piv) continue;
                if (rows[r1].size() + rows[r0].size() > max_w3_len || rows[r2].size() + rows[r0].size() > max_w3_len) continue;

                xor_sorted_u32_bl(rows[r1], rows[r0]);
                xor_sorted_u32_bl(hist_orig[r1], hist_orig[r0]);
                xor_sorted_u32_bl(rows[r2], rows[r0]);
                xor_sorted_u32_bl(hist_orig[r2], hist_orig[r0]);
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

    if (res.null_vecs.size() >= max_null_vecs) {
        res.la_s = now_sec() - t0;
        return res;
    }

    // Compact active rows and active columns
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
    res.sge_s = now_sec() - t0;
    if (R == 0 || C == 0) {
        res.la_s = res.sge_s;
        return res;
    }

    std::vector<u8> scratch_par(n_orig, 0);

    // Dispatch: Block Lanczos for >= 512 cols (and >= 512 rows), exact dense fallback for tiny matrices!
    if (!force_dense && C >= 512 && R >= 512) {
        res.used_block_lanczos = true;
        std::vector<int> col_map(n_cols, -1);
        for (size_t i = 0; i < C; ++i) col_map[act_cols[i]] = (int)i;

        std::vector<std::vector<u32>> compact_cols(R);
        size_t nnz_tot = 0;
        for (size_t r = 0; r < R; ++r) {
            const auto& src = rows[active_rows[r]];
            auto& dst = compact_cols[r];
            dst.reserve(src.size());
            for (u32 c : src) dst.push_back((u32)col_map[c]);
            nnz_tot += dst.size();
        }
        res.sge_nnz = nnz_tot;

        size_t need = max_null_vecs - res.null_vecs.size();
        auto bl = solve_block_lanczos_gf2(C, compact_cols, need, n_threads);
        res.bl_iters = bl.iterations;
        res.bl_attempts = bl.attempts;
        res.bl_s = bl.elapsed_s;

        for (const auto& nv : bl.null_vecs) {
            if (res.null_vecs.size() >= max_null_vecs) break;
            auto orig_comb = reconstruct_orig_comb(nv, active_rows, hist_orig, scratch_par);
            if (!orig_comb.empty()) res.null_vecs.push_back(std::move(orig_comb));
        }

        res.la_s = now_sec() - t0;
        return res;
    }

    // Exact transposed dense GE fallback for tiny matrices (< 512 cols or force_dense)
    std::sort(act_cols.begin(), act_cols.end(), [&](u32 a, u32 b) {
        return (act_col_deg[a] != act_col_deg[b]) ? (act_col_deg[a] < act_col_deg[b]) : (a < b);
    });
    std::vector<int> col_map(n_cols, -1);
    for (size_t i = 0; i < C; ++i) col_map[act_cols[i]] = (int)i;

    const size_t W_row = (R + 63) / 64;
    std::vector<u64> A(C * W_row, 0);
    for (size_t r = 0; r < R; ++r) {
        const size_t wr = r >> 6;
        const u64 bit = 1ULL << (r & 63);
        for (u32 c : rows[active_rows[r]]) {
            A[(size_t)col_map[c] * W_row + wr] |= bit;
        }
    }

    std::vector<u32> piv_row_idx, piv_col, targets;
    piv_row_idx.reserve(C);
    piv_col.reserve(C);
    targets.reserve(C);
    std::vector<u8> is_piv_col(R, 0);

    for (size_t k = 0; k < C; ++k) {
        const u64* __restrict rk = A.data() + k * W_row;
        size_t w0 = 0;
        while (w0 < W_row && rk[w0] == 0) ++w0;
        if (w0 == W_row) continue;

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
        for (u32 j : targets) {
            u64* __restrict dst = A.data() + (size_t)j * W_row;
            for (size_t w = w0; w < W_row; ++w) dst[w] ^= rk[w];
        }
    }

    const size_t rank = piv_col.size();
    std::vector<u64> v(W_row, 0);
    std::vector<u32> ar_subset;
    ar_subset.reserve(R);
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
            if (__builtin_parityll(acc)) v[w0] |= (1ULL << (pc & 63));
        }

        ar_subset.clear();
        for (size_t w = 0; w < W_row; ++w) {
            u64 word = v[w];
            while (word) {
                int b = __builtin_ctzll(word);
                word &= (word - 1);
                ar_subset.push_back((u32)((w << 6) + (size_t)b));
            }
        }
        auto orig_comb = reconstruct_orig_comb(ar_subset, active_rows, hist_orig, scratch_par);
        if (!orig_comb.empty()) res.null_vecs.push_back(std::move(orig_comb));
    }

    res.la_s = now_sec() - t0;
    return res;
}

} // namespace open3
