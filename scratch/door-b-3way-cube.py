"""
Explore 3-way hyper-crossings:
  1. T_3(x1,x2,x3, y1,y2,y3) = [x1=y1][x2=y2][x3=y3] across the 3 cuts:
       X: (x1,x2,x3) | (y1,y2,y3)
       Y: (x1,x2,y3) | (y1,y2,x3)
       Z: (x1,y2,x3) | (y1,x2,y3)
     Full rank = N^3 across every cut (total 9 log2 N bits).
     Compute minimum 3-way partition rank P^(3)(N) and optimal 3-piece / k-piece
     decompositions at N = 2 (8x8 matrices!) and N = 3 (27x27 matrices!),
     plus their exact 3-way tensor-power rho^(3)_tensor!
  2. T_cube = [x1=y1][x2=y2][x3=y3][x4=y4] at N = 2 (16x16 across X, Y, Z).
"""

import math
import numpy as np


def make_T3(N: int, dtype=np.float64):
    """6-tensor T[x1,x2,x3, y1,y2,y3] = [x1=y1][x2=y2][x3=y3]."""
    T = np.zeros((N, N, N, N, N, N), dtype=dtype)
    for a in range(N):
        for b in range(N):
            for c in range(N):
                T[a, b, c, a, b, c] = 1.0
    return T


def flat_X(T, N):
    # (x1,x2,x3) | (y1,y2,y3)
    return T.reshape(N**3, N**3)


def unflat_X(M, N):
    return M.reshape(N, N, N, N, N, N)


def flat_Y(T, N):
    # (x1,x2,y3) | (y1,y2,x3) => axes (0,1,5, 3,4,2)
    return T.transpose(0, 1, 5, 3, 4, 2).reshape(N**3, N**3)


def unflat_Y(M, N):
    return M.reshape(N, N, N, N, N, N).transpose(0, 1, 5, 3, 4, 2)


def flat_Z(T, N):
    # (x1,y2,x3) | (y1,x2,y3) => axes (0,4,2, 3,1,5)
    return T.transpose(0, 4, 2, 3, 1, 5).reshape(N**3, N**3)


def unflat_Z(M, N):
    return M.reshape(N, N, N, N, N, N).transpose(0, 4, 2, 3, 1, 5)


def flat_W(T, N):
    # 4th cut W: (x1,y2,y3) | (y1,x2,x3) => axes (0,4,5, 3,1,2)
    return T.transpose(0, 4, 5, 3, 1, 2).reshape(N**3, N**3)


def unflat_W(M, N):
    return M.reshape(N, N, N, N, N, N).transpose(0, 4, 5, 3, 1, 2)


FLATS = [flat_X, flat_Y, flat_Z, flat_W]
UNFLATS = [unflat_X, unflat_Y, unflat_Z, unflat_W]


def proj_rank(M, r):
    if r <= 0:
        return np.zeros_like(M)
    if r >= min(M.shape):
        return M.copy()
    U, s, Vh = np.linalg.svd(M, full_matrices=False)
    return (U[:, :r] * s[:r]) @ Vh[:r, :]


def solve_3way(N: int, targets_per_piece, n_cuts=3, is_complex=False, max_iter=2000, trials=8, tol=1e-5, seed=42):
    """
    Search for A_1 + ... + A_k = T_3 where piece s has rank <= targets_per_piece[s][cut]
    across cut in range(n_cuts).
    Uses active-copy weighted product-space RAAR/DR.
    """
    rng = np.random.default_rng(seed)
    dtype = np.complex128 if is_complex else np.float64
    T3 = make_T3(N, dtype=dtype)
    M = N**3
    k = len(targets_per_piece)
    shape = (N,) * 6

    active = [[c for c in range(n_cuts) if targets_per_piece[s][c] < M] for s in range(k)]
    ms = [max(1, len(a)) for a in active]
    inv_m_sum = sum(1.0 / m for m in ms)

    def rand_t():
        if is_complex:
            return (rng.standard_normal(shape) + 1j * rng.standard_normal(shape)) / math.sqrt(2 * M)
        return rng.standard_normal(shape) / math.sqrt(M)

    def P_1(state):
        out = []
        for s in range(k):
            entry = {}
            for c in active[s]:
                r = targets_per_piece[s][c]
                entry[c] = UNFLATS[c](proj_rank(FLATS[c](state[s][c], N), r), N)
            if not active[s]:
                entry[-1] = state[s][-1].copy()
            out.append(entry)
        return out

    def P_2(state):
        avgs = [sum(state[s].values()) / len(state[s]) for s in range(k)]
        delta = (T3 - sum(avgs)) / inv_m_sum
        Zs = [avgs[s] + delta / ms[s] for s in range(k)]
        out = [{key: Zs[s].copy() for key in state[s]} for s in range(k)]
        return out, Zs

    best_err = 1e9
    best_As = None

    for tr in range(trials):
        state = []
        for s in range(k):
            base = T3 / k + 0.25 * rand_t()
            entry = {}
            for c in active[s]:
                entry[c] = base + 0.05 * rand_t()
            if not active[s]:
                entry[-1] = base
            state.append(entry)
        beta = 0.85 if (tr % 2 == 0) else 1.0
        for it in range(max_iter):
            A1 = P_1(state)
            R1 = [{key: 2.0 * A1[s][key] - state[s][key] for key in state[s]} for s in range(k)]
            A2, Zs = P_2(R1)
            state = [
                {key: beta * (state[s][key] + A2[s][key] - A1[s][key]) + (1.0 - beta) * A1[s][key] for key in state[s]}
                for s in range(k)
            ]
            if (it + 1) % 100 == 0:
                err_sq = 0.0
                for s in range(k):
                    for c in active[s]:
                        mat = FLATS[c](Zs[s], N)
                        err_sq += float(np.linalg.norm(mat - proj_rank(mat, targets_per_piece[s][c])) ** 2)
                err = math.sqrt(err_sq) / float(np.linalg.norm(T3))
                if err < best_err:
                    best_err = err
                    best_As = [z.copy() for z in Zs]
                if err < tol:
                    return True, err, best_As
    return best_err < tol, best_err, best_As


def verify_3way(As, N, n_cuts=3, tol=1e-4):
    T3 = make_T3(N, dtype=As[0].dtype)
    err = float(np.linalg.norm(sum(As) - T3) / np.linalg.norm(T3))
    ranks = []
    for A in As:
        r_piece = []
        for c in range(n_cuts):
            sv = np.linalg.svd(FLATS[c](A, N), compute_uv=False)
            r_piece.append(int(np.sum(sv > tol * max(1.0, sv[0]))))
        ranks.append(tuple(r_piece))
    return err, ranks


def tensor_power_rho_multi(ranks_list, N, n_cuts=3):
    """
    For a k-piece decomposition where piece s has ranks (r_{s,0}, ..., r_{s,n_cuts-1}),
    if we group the t-th tensor power by the FULL count vector (a_1, ..., a_k) with sum a_s = t
    (which has C(t+k-1, k-1) = O(lambda^{k-1}) = poly(lambda) pieces!!):
    WAIT A SECOND! Grouping by the FULL count vector (a_1,...,a_k) is STRICTLY BETTER than 1D T^s!
    For fixed empirical distribution p = (p_1,...,p_k) (sum p_s = 1):
      (1/t) log2 rank_cut(B_{p*t}) <= H(p) + sum_s p_s * log2(r_{s, cut})!
    So asymptotic multi-way rho_tensor <= max_{p in Simplex_k} [ (1/n_cuts) sum_{c=0}^{n_cuts-1} (H(p) + sum_s p_s log2 r_{s,c}) ] / (3 log2 N)
                                        = max_{p in Simplex_k} [ H(p) + sum_s p_s * mean_c(log2 r_{s,c}) ] / (3 log2 N)!!
    WAIT: THAT'S EXACT AND CLOSED-FORM BY GIBBS' INEQUALITY!!
      max_p [ H(p) + sum_s p_s * v_s ] = log2( sum_s 2^{v_s} )!!
    WHERE v_s = mean_c(log2 r_{s, c}) = log2( (prod_c r_{s, c})^(1/n_cuts) )!!
    """
    # Compute exact Gibbs maximum!
    geom_sum = 0.0
    for r_tuple in ranks_list:
        geom = 1.0
        for r in r_tuple:
            geom *= max(1, r)
        geom_sum += geom ** (1.0 / n_cuts)
    return math.log2(geom_sum) / (3.0 * math.log2(N))


if __name__ == "__main__":
    print("=== PART 1: EXACT 3-WAY PARTITION RANK & DECOMPOSITIONS OF T_3 AT N = 2 (8x8 cuts) ===")
    # Test 3-piece symmetric (r, 8, 8) + (8, r, 8) + (8, 8, r) on N = 2 (3 cuts X, Y, Z)
    print("\n--- 3-piece (r,8,8)+(8,r,8)+(8,8,r) on N=2 (3 cuts) ---")
    for r in [1, 2, 3, 4]:
        ok, err, As = solve_3way(2, [(r, 8, 8), (8, r, 8), (8, 8, r)], n_cuts=3, max_iter=1500, trials=6)
        if ok:
            verr, rks = verify_3way(As, 2, 3)
            rho_s = max(sum(math.log2(x) for x in rk) / 9.0 for rk in rks)
            rho_tp = tensor_power_rho_multi(rks, 2, 3)
            print(f"  r={r}: FOUND! err={verr:.2e} ranks={rks} | single_rho={rho_s:.4f} | full-count tp_rho={rho_tp:.4f}")
        else:
            print(f"  r={r}: failed (err={err:.2e})")

    # Test 3-piece with TWO low-rank cuts per piece: (r1, r2, 8) + (8, r1, r2) + (r2, 8, r1)!
    print("\n--- 3-piece cyclic (r1,r2,8)+(8,r1,r2)+(r2,8,r1) on N=2 (3 cuts) ---")
    for r1, r2 in [(1, 2), (1, 3), (1, 4), (2, 2), (2, 3), (2, 4), (3, 3), (3, 4), (4, 4)]:
        ok, err, As = solve_3way(2, [(r1, r2, 8), (8, r1, r2), (r2, 8, r1)], n_cuts=3, max_iter=2000, trials=6)
        if ok:
            verr, rks = verify_3way(As, 2, 3)
            rho_s = max(sum(math.log2(x) for x in rk) / 9.0 for rk in rks)
            rho_tp = tensor_power_rho_multi(rks, 2, 3)
            print(f"  ({r1},{r2},8): FOUND! err={verr:.2e} ranks={rks} | single_rho={rho_s:.4f} | full-count tp_rho={rho_tp:.4f}")
        else:
            print(f"  ({r1},{r2},8): failed (err={err:.2e})")

    # Test 4-piece across ALL 4 cuts X, Y, Z, W on N = 2!
    print("\n--- 4-piece symmetric across ALL 4 cuts (X, Y, Z, W) on N=2 ---")
    for r1, r2 in [(1, 8), (2, 8), (1, 4), (2, 4), (1, 2), (2, 2), (3, 3), (4, 4)]:
        targets = [
            (r1, r2, 8, 8),
            (8, r1, r2, 8),
            (8, 8, r1, r2),
            (r2, 8, 8, r1),
        ]
        ok, err, As = solve_3way(2, targets, n_cuts=4, max_iter=2000, trials=6)
        if ok:
            verr, rks = verify_3way(As, 2, 4)
            rho_s = max(sum(math.log2(x) for x in rk) / 12.0 for rk in rks)
            rho_tp = tensor_power_rho_multi(rks, 2, 4)
            print(f"  ({r1},{r2},8,8): FOUND! err={verr:.2e} ranks={rks} | single_rho={rho_s:.4f} | full-count tp_rho={rho_tp:.4f}")
        else:
            print(f"  ({r1},{r2},8,8): failed (err={err:.2e})")

    # Test 4-piece with 3 low-rank cuts! (r, r, r, 8) etc.!
    print("\n--- 4-piece (r,r,r,8) cyclic across 4 cuts on N=2 ---")
    for r in [1, 2, 3, 4]:
        targets = [(8, r, r, r), (r, 8, r, r), (r, r, 8, r), (r, r, r, 8)]
        ok, err, As = solve_3way(2, targets, n_cuts=4, max_iter=2000, trials=6)
        if ok:
            verr, rks = verify_3way(As, 2, 4)
            rho_s = max(sum(math.log2(x) for x in rk) / 12.0 for rk in rks)
            rho_tp = tensor_power_rho_multi(rks, 2, 4)
            print(f"  r={r}: FOUND! err={verr:.2e} ranks={rks} | single_rho={rho_s:.4f} | full-count tp_rho={rho_tp:.4f}")
        else:
            print(f"  r={r}: failed (err={err:.2e})")

    # Also test 2-way T_2 (standard crossing) with exact Gibbs multi-count formula on N=2, 3, 4, 8!
    print("\n=== SANITY CHECK: GIBBS MULTI-COUNT FORMULA ON 2-WAY KNOWN IDENTITIES ===")
    # For N=2 Brauer: (1, 4) + (4, 1) -> geom_sum = 2 + 2 = 4 -> log2(4) / (2*1) = 1.000 (wait: need subadd over all 2-partitions!)
    # For N=8 Octonions: (8, 64) + (64, 8) -> geom_sum = sqrt(512) + sqrt(512) = 32*sqrt(2) = 2^{5.5} -> 5.5 / (2*3) = 11/12 = 0.9167!
    print(f"  Octonions N=8 (8,64)+(64,8): log2(2*sqrt(8*64))/(2*3) = {math.log2(2*math.sqrt(8*64))/6:.5f} (exact 11/12=0.91667)")
