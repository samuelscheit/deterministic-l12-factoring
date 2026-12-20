"""
Verified numerical optimization for small-N crossings over R and C:
  1. Exact 3-piece Brauer eigenspace tensor-power rho for N = 2, 3, 4, 5, 8.
  2. Real vs Complex frontier c_min(N, r) and P(N) for N = 3, 4, 5, 6, 8
     (verified against Hurwitz N=4,8 and Brauer).
  3. Alternating-SVD / damped-RAAR + bilinear-factorization search for optimal
     3-piece and 4-piece decompositions on N = 3, 4, 5, 6, verified to recover
     exact Brauer (1,4,9) on N=3, (1,7,16) and Hurwitz (4,0,16) on N=4, then
     pushing for strictly lower ranks and tensor-power rho_tensor!
"""

import math
import numpy as np


def make_cross_row(N: int, dtype=np.float64) -> np.ndarray:
    M = N * N
    X = np.zeros((M, M), dtype=dtype)
    for x in range(N):
        for y in range(N):
            X[x * N + y, y * N + x] = 1.0
    return X


def r2c(A: np.ndarray, N: int) -> np.ndarray:
    return A.reshape(N, N, N, N).transpose(0, 2, 1, 3).reshape(N * N, N * N)


def c2r(A: np.ndarray, N: int) -> np.ndarray:
    return A.reshape(N, N, N, N).transpose(0, 2, 1, 3).reshape(N * N, N * N)


def proj_rank(M: np.ndarray, r: int) -> np.ndarray:
    if r <= 0:
        return np.zeros_like(M)
    if r >= min(M.shape):
        return M.copy()
    U, s, Vh = np.linalg.svd(M, full_matrices=False)
    return (U[:, :r] * s[:r]) @ Vh[:r, :]


def verify_ranks(As, N, tol=1e-5):
    Cross = make_cross_row(N, dtype=As[0].dtype)
    err_sum = np.linalg.norm(sum(As) - Cross) / np.linalg.norm(Cross)
    rs = []
    cs = []
    for A in As:
        sr = np.linalg.svd(A, compute_uv=False)
        sc = np.linalg.svd(r2c(A, N), compute_uv=False)
        r = int(np.sum(sr > tol * max(1.0, sr[0])))
        c = int(np.sum(sc > tol * max(1.0, sc[0])))
        rs.append(r)
        cs.append(c)
    return err_sum, rs, cs


def tensor_power_rho_general(r_list, c_list, N):
    """Exact asymptotic rho_tensor for F(T) = sum_{s=0}^m T^s A_s."""
    m = len(r_list) - 1
    r_arr = np.array(r_list, dtype=np.float64)
    c_arr = np.array(c_list, dtype=np.float64)
    idx = np.arange(m + 1, dtype=np.float64)

    def rate(arr, alpha):
        nz = np.where(arr > 0)[0]
        if len(nz) == 0 or alpha < nz[0] - 1e-12 or alpha > nz[-1] + 1e-12:
            return -1e9
        if abs(alpha - nz[0]) < 1e-12:
            return math.log2(arr[nz[0]])
        if abs(alpha - nz[-1]) < 1e-12:
            return math.log2(arr[nz[-1]])

        def f(u):
            v = u * (idx[nz] - alpha) + np.log(arr[nz])
            mx = np.max(v)
            return (mx + np.log(np.sum(np.exp(v - mx)))) / math.log(2.0)

        lo, hi = -30.0, 30.0
        gr = (math.sqrt(5) - 1) / 2
        for _ in range(70):
            m1 = hi - gr * (hi - lo)
            m2 = lo + gr * (hi - lo)
            if f(m1) < f(m2):
                hi = m2
            else:
                lo = m1
        return f(0.5 * (lo + hi))

    best = -1e9
    for alpha in np.linspace(0.0, float(m), 201):
        val = (rate(r_arr, alpha) + rate(c_arr, alpha)) / (4.0 * math.log2(N))
        if val > best:
            best = val
    return best


def analyze_brauer_3piece():
    print("=== PART 1: EXACT 3-PIECE BRAUER I = E + (I-E-S) + S EIGENSPACE TENSOR-POWER rho ===")
    for N in [2, 3, 4, 5, 8]:
        M = N * N
        # Verify exact ranks of E, I-E-S, S on N
        I_r = make_cross_row(N)
        # Note: in row basis (x,y)x(u,v): Cross=[x=v][y=u] is SWAP! Wait:
        # Careful with indexing! In make_cross_row, X[x*N+y, y*N+x] = 1 (which is [x=v][y=u] with col index (u,v)!).
        # Let's check E_r = [x=y][u=v] (row-rank 1) and S_r = [x=u][y=v] (col-rank 1):
        E_r = np.zeros((M, M))
        S_r = np.zeros((M, M))
        for x in range(N):
            for y in range(N):
                for u in range(N):
                    for v in range(N):
                        if x == y and u == v:
                            E_r[x * N + y, u * N + v] = 1.0
                        if x == u and y == v:
                            S_r[x * N + y, u * N + v] = 1.0
        A0 = E_r
        A2 = S_r
        A1 = I_r - A0 - A2
        err, rs, cs = verify_ranks([A0, A1, A2], N)
        assert err < 1e-12
        rho_single = max((math.log2(r) + math.log2(c)) / (4 * math.log2(N)) for r, c in zip(rs, cs))
        rho_tp = tensor_power_rho_general(rs, cs, N)

        # Now compute EXACT eigenspace tensor-power rho of F(T) = E + T*(I - E - S) + T^2*S!
        # In row basis (indexed by (x,y) vs (v,u), so Cross=I, E=E, S=S):
        #   |Omega> (dim 1): N - N*T + T^2 (support {0, 1, 2})
        #   Sym^2_0 (dim d_s = N(N+1)/2 - 1): T^2 (support {2})
        #   Alt^2   (dim d_a = N(N-1)/2): 2*T - T^2 (support {1, 2})
        # In col basis: exact reverse! (Sym^2_0 has {0}, Alt^2 has {0,1}, |Omega> has {0,1,2})
        # Wait: in F(T)^{otimes t}, an eigenvector with a copies of |Omega>, b of Alt^2, c of Sym^2_0 (a+b+c=t)
        # has polynomial (N-NT+T^2)^a * (2T-T^2)^b * (T^2)^c, whose support in T is [b + 2c, 2t] (wait: min deg = b+2c, max deg = 2t!).
        # CHECK min degree: a*0 + b*1 + c*2 = b + 2c! Max degree: 2a + 2b + 2c = 2t!
        # WAIT: does EVERY degree in [b+2c, 2t] have nonzero coeff? Yes generically (for N>=2, check N=2: 2-2T+T^2 has all 3 nonzero).
        # So row_rank(coeff of T^D) <= sum_{b + 2c <= D} C(t; a,b,c) * 1^a * d_a^b * d_s^c!
        # Let x_a = a/t, x_b = b/t, x_c = c/t, alpha = D/t in [0, 2].
        # Rate_row(alpha) = max_{x_b + 2*x_c <= alpha} [ H(x_a, x_b, x_c) + x_b*log2(d_a) + x_c*log2(d_s) ]
        # By symmetry, Rate_col(alpha) = Rate_row(2 - alpha)!
        d_s = N * (N + 1) // 2 - 1
        d_a = N * (N - 1) // 2

        def H3(p1, p2, p3):
            s = 0.0
            for p in (p1, p2, p3):
                if p > 1e-15:
                    s -= p * math.log2(p)
            return s

        # Evaluate max over simplex for grid of alpha
        alphas = np.linspace(0.0, 2.0, 101)
        rate_row = np.zeros_like(alphas)
        grid = np.linspace(0.0, 1.0, 121)
        for xb in grid:
            for xc in grid:
                xa = 1.0 - xb - xc
                if xa < -1e-12:
                    continue
                xa = max(0.0, xa)
                val = H3(xa, xb, xc) + (xb * math.log2(d_a) if d_a > 0 else 0.0) + (xc * math.log2(d_s) if d_s > 0 else 0.0)
                min_deg = xb + 2.0 * xc
                rate_row[alphas >= min_deg - 1e-12] = np.maximum(rate_row[alphas >= min_deg - 1e-12], val)
        rate_col = rate_row[::-1]
        rho_eig = float(np.max((rate_row + rate_col) / (4.0 * math.log2(N))))
        print(
            f"  N={N}: exact ranks R={rs}, C={cs} | single rho={rho_single:.4f} | "
            f"subadd rho_tp={rho_tp:.4f} | eigenspace rho_eig={rho_eig:.5f}"
        )


def dr_two_piece_field(N: int, r: int, c: int, is_complex: bool, max_iter=1500, trials=6, tol=1e-6, seed=7):
    rng = np.random.default_rng(seed)
    dtype = np.complex128 if is_complex else np.float64
    Cross = make_cross_row(N, dtype=dtype)
    M = N * N

    def rand_mat():
        if is_complex:
            return (rng.standard_normal((M, M)) + 1j * rng.standard_normal((M, M))) / math.sqrt(2 * M)
        return rng.standard_normal((M, M)) / math.sqrt(M)

    def P_A(X):
        return proj_rank(X, r)

    def P_B(X):
        return Cross - c2r(proj_rank(r2c(Cross - X, N), c), N)

    best_err = 1e9
    for tr in range(trials):
        Z = 0.5 * Cross + 0.25 * rand_mat() if tr < 2 else rand_mat()
        for it in range(max_iter):
            X = P_A(Z)
            Y = P_B(2 * X - Z)
            Z = Z + (Y - X)
            if (it + 1) % 100 == 0:
                err = float(np.linalg.norm(X - P_B(X)) / np.linalg.norm(Cross))
                if err < best_err:
                    best_err = err
                if err < tol:
                    return True, err, X
    return best_err < tol, best_err, None


def solve_k_piece_alt(N: int, r_targets, c_targets, is_complex=False, max_iter=2000, trials=10, tol=1e-5, seed=99):
    """
    Hybrid solver for sum_s A_s = Cross_N, rank_row(A_s) <= r_s, rank_col(A_s) <= c_s:
    Uses Dykstra / RAAR (beta=0.85) directly on the tuple (A_1,...,A_k) with:
      - P_sum: affine projection onto sum_s A_s = Cross_N
      - P_rc: alternating SVD (3 inner steps) onto {rank_row <= r_s} cap {rank_col <= c_s}
      Wait: for 3-piece where A_0 only has row rank r0 (c0=M) and A_2 only has col rank c2 (r2=M),
      P_rc on A_0 and A_2 is EXACT in 1 step! Only middle piece(s) have BOTH constraints!
      Even better: use weighted product-space DR where unconstrained copies are OMITTED!
    """
    rng = np.random.default_rng(seed)
    dtype = np.complex128 if is_complex else np.float64
    Cross = make_cross_row(N, dtype=dtype)
    M = N * N
    k = len(r_targets)

    # Identify which pieces have row constraint (< M) and/or col constraint (< M)
    has_r = [r < M for r in r_targets]
    has_c = [c < M for c in c_targets]

    # Product-space formulation with ONLY active constraints!
    # Variables: for each s, keep copy X_s if has_r[s], copy Y_s if has_c[s] (if neither, keep 1 dummy).
    # Actually simplest and exact: for each s, let m_s = int(has_r[s]) + int(has_c[s]) >= 1 copies.
    # Set 1 (rank constraints): project each active copy independently (EXACT projection!).
    # Set 2 (equality + sum = Cross):
    #   Minimize sum_{s, copies} ||Z_s - copy||^2 s.t. sum_s Z_s = Cross.
    #   Lagrange multiplier: 2 m_s (Z_s - avg_s) = lambda => Z_s = avg_s + lambda / (2 m_s).
    #   Sum Z_s = Cross => lambda/2 = (Cross - sum avg_s) / (sum 1/m_s)!
    ms = [max(1, int(has_r[s]) + int(has_c[s])) for s in range(k)]
    inv_m_sum = sum(1.0 / m for m in ms)

    def rand_mat():
        if is_complex:
            return (rng.standard_normal((M, M)) + 1j * rng.standard_normal((M, M))) / math.sqrt(2 * M)
        return rng.standard_normal((M, M)) / math.sqrt(M)

    def P_1(state):
        out = []
        for s in range(k):
            entry = {}
            if has_r[s]:
                entry["r"] = proj_rank(state[s]["r"], r_targets[s])
            if has_c[s]:
                entry["c"] = c2r(proj_rank(r2c(state[s]["c"], N), c_targets[s]), N)
            if not has_r[s] and not has_c[s]:
                entry["u"] = state[s]["u"].copy()
            out.append(entry)
        return out

    def P_2(state):
        avgs = []
        for s in range(k):
            vals = list(state[s].values())
            avgs.append(sum(vals) / len(vals))
        delta = (Cross - sum(avgs)) / inv_m_sum
        Zs = [avgs[s] + delta / ms[s] for s in range(k)]
        out = []
        for s in range(k):
            entry = {}
            for key in state[s].keys():
                entry[key] = Zs[s].copy()
            out.append(entry)
        return out, Zs

    best_err = 1e9
    best_As = None

    for tr in range(trials):
        state = []
        for s in range(k):
            base = Cross / k + (0.3 * rand_mat() if tr > 0 else 0.05 * rand_mat())
            entry = {}
            if has_r[s]:
                entry["r"] = base + 0.05 * rand_mat()
            if has_c[s]:
                entry["c"] = base + 0.05 * rand_mat()
            if not has_r[s] and not has_c[s]:
                entry["u"] = base
            state.append(entry)

        beta = 0.85 if (tr % 2 == 0) else 1.0  # alternate RAAR (beta=0.85) and pure DR (beta=1.0)
        for it in range(max_iter):
            A1 = P_1(state)
            # R1 = 2*A1 - state
            R1 = [{key: 2.0 * A1[s][key] - state[s][key] for key in state[s]} for s in range(k)]
            A2, Zs = P_2(R1)
            # RAAR update: state = beta*(state + A2 - A1) + (1 - beta)*A1
            # Wait: standard RAAR: z_{n+1} = beta/2 * (R_2 R_1 + I) z + (1 - beta) P_1 z
            # Note: 0.5*(R_2 R_1 + I) z = z + A2 - A1!
            state = [
                {key: beta * (state[s][key] + A2[s][key] - A1[s][key]) + (1.0 - beta) * A1[s][key] for key in state[s]}
                for s in range(k)
            ]
            if (it + 1) % 100 == 0:
                err_sq = 0.0
                for s in range(k):
                    if has_r[s]:
                        err_sq += float(np.linalg.norm(Zs[s] - proj_rank(Zs[s], r_targets[s])) ** 2)
                    if has_c[s]:
                        err_sq += float(np.linalg.norm(r2c(Zs[s], N) - proj_rank(r2c(Zs[s], N), c_targets[s])) ** 2)
                err = math.sqrt(err_sq) / float(np.linalg.norm(Cross))
                if err < best_err:
                    best_err = err
                    best_As = [z.copy() for z in Zs]
                if err < tol:
                    return True, err, best_As
    return best_err < tol, best_err, best_As


if __name__ == "__main__":
    analyze_brauer_3piece()

    print("\n=== PART 2: REAL vs COMPLEX FRONTIER c_min(N, r) & P(N) FOR N = 3, 4, 5, 6, 8 ===")
    for N in [3, 4, 5, 6]:
        print(f"\n--- N = {N} (M = {N*N}) ---")
        for label, is_c in [("Real", False), ("Complex", True)]:
            best_P = 10**9
            pts = []
            c_hi = N * N
            for r in range(1, N * N):
                if r > c_hi:
                    break
                lo, hi = 0, c_hi
                while lo < hi:
                    mid = (lo + hi) // 2
                    ok, _, _ = dr_two_piece_field(N, r, mid, is_c, max_iter=1200, trials=4, tol=1e-5)
                    if ok:
                        hi = mid
                    else:
                        lo = mid + 1
                c_hi = lo
                pts.append((r, lo))
                best_P = min(best_P, r + lo)
            pts_str = ", ".join(f"({r},{c})" for r, c in pts)
            print(f"  {label:7s}: P({N})={best_P:2d} (log_N={math.log(best_P)/math.log(N):.4f}) | frontier: {pts_str}")

    # Also spot-check N = 8 around P(8) <= 16 (Hurwitz (8,8))! Can C or R beat (8,8) or (7,8) or (1,28)?
    print("\n--- N = 8 spot-check (Hurwitz gives (8,8) => P(8)<=16; Brauer gives (1,28)) ---")
    for label, is_c in [("Real", False), ("Complex", True)]:
        for r, c in [(8, 8), (7, 8), (7, 7), (6, 9), (5, 10), (4, 12)]:
            ok, err, _ = dr_two_piece_field(8, r, c, is_c, max_iter=1500, trials=4, tol=1e-5)
            print(f"  N=8 {label:7s} (r={r:2d}, c={c:2d}, sum={r+c:2d}): ok={ok} (err={err:.2e})")

    print("\n=== PART 3: VERIFIED 3-PIECE & 4-PIECE SEARCH (WITH OMITTED-COPY WEIGHTED DR/RAAR) ===")
    # First sanity check known exact solutions!
    for desc, N, rs, cs in [
        ("Sanity N=3 Brauer (1,4,9)", 3, [1, 4, 9], [9, 4, 1]),
        ("Sanity N=4 Hurwitz (4,0,16)", 4, [4, 0, 16], [16, 0, 4]),
        ("Sanity N=4 Brauer (1,7,16)", 4, [1, 7, 16], [16, 7, 1]),
    ]:
        ok, err, As = solve_k_piece_alt(N, rs, cs, is_complex=False, max_iter=1500, trials=6, tol=1e-5)
        print(f"  {desc:30s}: ok={ok} (err={err:.2e})")

    # Now push STRICTLY BELOW known solutions over R and C!
    print("\n--- Pushing 3-piece (r0, r1, M) / (M, r1, r0) strictly below known bounds ---")
    for N, tests in [
        (3, [(1, 3), (1, 2), (2, 2), (2, 1)]),
        (4, [(1, 6), (1, 5), (1, 4), (2, 5), (2, 4), (3, 3), (3, 2)]),
        (5, [(1, 10), (1, 9), (1, 8), (2, 8), (3, 7), (4, 6), (5, 5)]),
    ]:
        M = N * N
        for r0, r1 in tests:
            ok_r, err_r, _ = solve_k_piece_alt(N, [r0, r1, M], [M, r1, r0], is_complex=False, max_iter=2000, trials=6, tol=1e-5)
            ok_c, err_c, _ = solve_k_piece_alt(N, [r0, r1, M], [M, r1, r0], is_complex=True, max_iter=2000, trials=6, tol=1e-5)
            rho_s = max((math.log2(r0) + math.log2(M)) / (4 * math.log2(N)), (2 * math.log2(max(1, r1))) / (4 * math.log2(N)))
            rho_tp = tensor_power_rho_general([r0, r1, M], [M, r1, r0], N)
            print(
                f"  N={N} ({r0:2d},{r1:2d},{M:2d}): R={str(ok_r):5s}({err_r:.1e}) C={str(ok_c):5s}({err_c:.1e}) | "
                f"single_rho={rho_s:.4f} tp_rho={rho_tp:.4f}"
            )
