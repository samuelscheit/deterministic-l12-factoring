"""
Direct numerical optimization & algebraic search for crossing decompositions
on small N (N = 3, 4, 5, 6, 8):
  1. Measure the exact asymmetric frontier c_min(N, r) for R + C = Cross_N
     via Douglas-Rachford / alternating low-rank SVD projections.
  2. Measure exact minimum P(N) = min_{R+C=Cross_N} (rank_row(R) + rank_col(C)).
  3. Search for k-piece decompositions sum_{s=1}^k A_s = Cross_N minimizing
     max_s (log2 R_s + log2 C_s) / (4 log2 N) AND tensor-power rho_tensor!
     Especially test 3-piece (r0, r1, N^2) / (N^2, r1, r0) and multi-piece profiles.
"""

import math
import numpy as np


def make_cross_row(N: int) -> np.ndarray:
    """Crossing tensor [x=v][y=u] in row basis (x,y) x (u,v)."""
    M = N * N
    X = np.zeros((M, M), dtype=np.float64)
    for x in range(N):
        for y in range(N):
            X[x * N + y, y * N + x] = 1.0
    return X


def row_to_col(A_row: np.ndarray, N: int) -> np.ndarray:
    """Convert (x,y) x (u,v) -> (x,u) x (y,v)."""
    return A_row.reshape(N, N, N, N).transpose(0, 2, 1, 3).reshape(N * N, N * N)


def col_to_row(A_col: np.ndarray, N: int) -> np.ndarray:
    """Convert (x,u) x (y,v) -> (x,y) x (u,v)."""
    return A_col.reshape(N, N, N, N).transpose(0, 2, 1, 3).reshape(N * N, N * N)


def proj_rank(M: np.ndarray, r: int) -> np.ndarray:
    if r <= 0:
        return np.zeros_like(M)
    if r >= min(M.shape):
        return M.copy()
    U, s, Vt = np.linalg.svd(M, full_matrices=False)
    return (U[:, :r] * s[:r]) @ Vt[:r, :]


def dr_two_piece(N: int, r: int, c: int, max_iter=2000, trials=5, tol=1e-7, seed=42):
    """
    Search for R + C = Cross_N with rank_row(R) <= r and rank_col(C) <= c
    using Douglas-Rachford splitting on R:
      Set A: { R : rank_row(R) <= r }
      Set B: { R : rank_col(Cross_N - R) <= c }
    """
    rng = np.random.default_rng(seed)
    Cross = make_cross_row(N)
    M = N * N

    def P_A(X):
        return proj_rank(X, r)

    def P_B(X):
        C = Cross - X
        C_col = row_to_col(C, N)
        C_proj = col_to_row(proj_rank(C_col, c), N)
        return Cross - C_proj

    best_err = 1e9
    best_R = None

    for tr in range(trials):
        if tr == 0:
            Z = 0.5 * Cross + 0.1 * rng.standard_normal((M, M))
        else:
            Z = rng.standard_normal((M, M)) / math.sqrt(M)
        for it in range(max_iter):
            X = P_A(Z)
            Y = P_B(2 * X - Z)
            Z = Z + (Y - X)
            if (it + 1) % 100 == 0:
                err = np.linalg.norm(X - P_B(X)) / np.linalg.norm(Cross)
                if err < best_err:
                    best_err = err
                    best_R = X.copy()
                if err < tol:
                    return True, err, best_R
    return best_err < tol, best_err, best_R


def dr_k_piece(N: int, r_targets, c_targets, max_iter=3000, trials=6, tol=1e-6, seed=123):
    """
    Search for A_1, ..., A_k with:
      sum_s A_s = Cross_N
      rank_row(A_s) <= r_targets[s]
      rank_col(A_s) <= c_targets[s]
    using product-space Douglas-Rachford splitting (3 sets -> Pierra's product space):
      Each A_s has 2 copies (X_s, Y_s), constraint sets:
        Set 1: rank_row(X_s) <= r_s AND rank_col(Y_s) <= c_s
        Set 2: X_s = Y_s = Z_s AND sum_s Z_s = Cross_N
    """
    rng = np.random.default_rng(seed)
    Cross = make_cross_row(N)
    M = N * N
    k = len(r_targets)

    def P_1(X_list, Y_list):
        Xp = [proj_rank(X_list[s], r_targets[s]) for s in range(k)]
        Yp = [col_to_row(proj_rank(row_to_col(Y_list[s], N), c_targets[s]), N) for s in range(k)]
        return Xp, Yp

    def P_2(X_list, Y_list):
        # Minimize sum_s (||Z_s - X_s||^2 + ||Z_s - Y_s||^2) s.t. sum_s Z_s = Cross
        # Solution: avg_s = 0.5*(X_s + Y_s), Z_s = avg_s + (Cross - sum avg) / k
        avgs = [0.5 * (X_list[s] + Y_list[s]) for s in range(k)]
        diff = (Cross - sum(avgs)) / k
        Zs = [a + diff for a in avgs]
        return Zs, [z.copy() for z in Zs]

    best_err = 1e9
    best_As = None

    for tr in range(trials):
        X = [Cross / k + 0.15 * rng.standard_normal((M, M)) / math.sqrt(M) for _ in range(k)]
        Y = [x.copy() for x in X]
        for it in range(max_iter):
            A1X, A1Y = P_1(X, Y)
            R1X = [2 * a - x for a, x in zip(A1X, X)]
            R1Y = [2 * a - y for a, y in zip(A1Y, Y)]
            A2X, A2Y = P_2(R1X, R1Y)
            X = [x + a2 - a1 for x, a2, a1 in zip(X, A2X, A1X)]
            Y = [y + a2 - a1 for y, a2, a1 in zip(Y, A2Y, A1Y)]
            if (it + 1) % 150 == 0:
                # Check actual feasibility of A2X (which sums exactly to Cross)
                err_r = sum(np.linalg.norm(A2X[s] - proj_rank(A2X[s], r_targets[s])) ** 2 for s in range(k))
                err_c = sum(
                    np.linalg.norm(row_to_col(A2X[s], N) - proj_rank(row_to_col(A2X[s], N), c_targets[s])) ** 2
                    for s in range(k)
                )
                err = math.sqrt(err_r + err_c) / np.linalg.norm(Cross)
                if err < best_err:
                    best_err = err
                    best_As = [a.copy() for a in A2X]
                if err < tol:
                    return True, err, best_As
    return best_err < tol, best_err, best_As


def tensor_power_rho_sym(r_list, N):
    """For symmetric c_s = r_{m-s}, compute rho_tensor = inf_{x>0} log2(x^(-m/2) sum r_s x^s) / (2 log2 N)."""
    m = len(r_list) - 1
    r_arr = np.array(r_list, dtype=np.float64)
    idx = np.arange(m + 1, dtype=np.float64)
    us = np.linspace(-10, 10, 4001)
    best = 1e9
    for u in us:
        val = np.sum(r_arr * np.exp(u * (idx - m / 2.0)))
        if val < best:
            best = val
    return math.log2(best) / (2.0 * math.log2(N))


if __name__ == "__main__":
    print("=== PART 1: EXACT ASYMMETRIC FRONTIER c_min(N, r) & P(N) FOR N = 2, 3, 4, 5 ===")
    for N in [2, 3, 4, 5]:
        print(f"\n--- N = {N} (N^2 = {N*N}) ---")
        best_P = 10**9
        frontier = []
        # Binary search c_min(N, r) for r = 0..N^2
        # To keep runtime fast, scan r from 1 up to floor(N^2 / 2)
        c_hi = N * N
        for r in range(1, N * N):
            if r > c_hi:
                break
            # Find smallest c <= c_hi that succeeds
            lo, hi = 0, c_hi
            while lo < hi:
                mid = (lo + hi) // 2
                ok, err, _ = dr_two_piece(N, r, mid, max_iter=1500, trials=4, tol=1e-5)
                if ok:
                    hi = mid
                else:
                    lo = mid + 1
            c_min = lo
            c_hi = c_min
            frontier.append((r, c_min))
            best_P = min(best_P, r + c_min)
            print(f"  r={r:2d} -> c_min={c_min:2d} (r+c={r+c_min:2d}, alpha={math.log(r)/math.log(N):.3f}, beta={math.log(max(1,c_min))/math.log(N):.3f})")
        print(f"  => Best numerical P({N}) = {best_P} (ratio log_N(P(N)) = {math.log(best_P)/math.log(N):.4f})")

    print("\n=== PART 2: SYMMETRIC 3-PIECE (r0, r1, N^2) / (N^2, r1, r0) SEARCH ===")
    for N in [3, 4, 5]:
        M = N * N
        print(f"\n--- 3-piece on N = {N} (M = {M}) ---")
        for r0 in [1, 2, N]:
            if r0 >= M:
                continue
            # Binary search smallest r1 with A0(r0, M) + A1(r1, r1) + A2(M, r0) = Cross_N
            lo, hi = 1, M - 1
            best_ok_r1 = M
            while lo <= hi:
                mid = (lo + hi) // 2
                ok, err, As = dr_k_piece(N, [r0, mid, M], [M, mid, r0], max_iter=2500, trials=4, tol=1e-5)
                if ok:
                    best_ok_r1 = mid
                    hi = mid - 1
                else:
                    lo = mid + 1
            rho_single = max(
                (math.log2(r0) + math.log2(M)) / (4 * math.log2(N)),
                (2 * math.log2(best_ok_r1)) / (4 * math.log2(N)),
            )
            rho_tp = tensor_power_rho_sym([r0, best_ok_r1, M], N)
            print(
                f"  r0={r0:2d}: min r1={best_ok_r1:2d} | single-block rho={rho_single:.4f} | "
                f"tensor-power rho={rho_tp:.4f} (VOA=0.7071)"
            )
