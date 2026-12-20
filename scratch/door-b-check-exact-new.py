"""
1. Exact eigenspace tensor-power rho of 4-piece Octonion+Brauer on N=8 and Quaternion+Brauer on N=4.
2. High-precision check of N=4 (1,6,16) and inspection of exact structure of N=4 (3,2,16).
3. Exact F_p ranks of d-fermion NS super-VOA at N=8 (d=4, E2=3) and N=10 (d=5, E2=2),
   plus complete finite-lambda sweep (d up to 128) and Checkerboard K_{A,A} crossover comparison!
"""

import math
import os
import numpy as np
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))


def make_cross_row(N: int) -> np.ndarray:
    M = N * N
    X = np.zeros((M, M), dtype=np.float64)
    for x in range(N):
        for y in range(N):
            X[x * N + y, y * N + x] = 1.0
    return X


def r2c(A: np.ndarray, N: int) -> np.ndarray:
    return A.reshape(N, N, N, N).transpose(0, 2, 1, 3).reshape(N * N, N * N)


def c2r(A: np.ndarray, N: int) -> np.ndarray:
    return A.reshape(N, N, N, N).transpose(0, 2, 1, 3).reshape(N * N, N * N)


def test_octonion_brauer_eigenspace():
    print("=== PART 1: EXACT COMMUTATION & EIGENSPACE TENSOR-POWER OF OCTONION + BRAUER ON N = 8 ===")
    def phi(p, q):
        p1, p2, p3 = (p >> 2) & 1, (p >> 1) & 1, p & 1
        q1, q2, q3 = (q >> 2) & 1, (q >> 1) & 1, q & 1
        return (p1*q1 + p1*q2 + p1*q3 + p2*q2 + p2*q3 + p3*q3 + q1*p2*p3 + p1*q2*p3 + p1*p2*q3) % 2
    def sigma(p, q):
        return -1.0 if phi(p, q) else 1.0

    # Use row basis (x, y) x (v, u) so Cross = Identity! (Easier for eigenspace analysis!)
    N = 8
    M = 64
    I_r = np.eye(M)
    R_oct = np.zeros((M, M))
    C_oct = np.zeros((M, M))
    E_br = np.zeros((M, M))
    S_br = np.zeros((M, M))
    for x in range(N):
        for y in range(N):
            for v in range(N):
                for u in range(N):
                    r = x * N + y
                    c = v * N + u
                    if x == y and u == v:
                        E_br[r, c] = 1.0
                    if x == u and y == v:
                        S_br[r, c] = 1.0
                    if (x ^ y ^ u ^ v) == 0:
                        R_oct[r, c] = 0.5 * sigma(x, y) * sigma(v, u)
                        C_oct[r, c] = 0.5 * sigma(x, u) * sigma(v, y)

    assert np.allclose(R_oct + C_oct, I_r)

    # Check pairwise commutation of [I_r, E_br, S_br, R_oct, C_oct] in row basis!
    mats = {"E": E_br, "S": S_br, "R": R_oct, "C": C_oct}
    for k1, m1 in mats.items():
        for k2, m2 in mats.items():
            if k1 < k2:
                comm = np.linalg.norm(m1 @ m2 - m2 @ m1)
                print(f"  Row ||[{k1}, {k2}]|| = {comm:.2e}")

    # Notice: in (x,y) x (v,u), col basis is (x,u) x (v,y) => transpose (0, 3, 2, 1)!
    def to_col_vu(A):
        return A.reshape(N, N, N, N).transpose(0, 3, 2, 1).reshape(M, M)

    mats_c = {k: to_col_vu(m) for k, m in mats.items()}
    for k1, m1 in mats_c.items():
        for k2, m2 in mats_c.items():
            if k1 < k2:
                comm = np.linalg.norm(m1 @ m2 - m2 @ m1)
                print(f"  Col ||[{k1}, {k2}]|| = {comm:.2e}")

    # Compute joint eigenspaces of {E, S, R, C} in row basis if they commute!
    if np.linalg.norm(R_oct @ E_br - E_br @ R_oct) < 1e-8 and np.linalg.norm(R_oct @ S_br - S_br @ R_oct) < 1e-8:
        H = 1.13 * E_br + 2.71 * S_br + 5.39 * R_oct
        vals, vecs = np.linalg.eigh(H)
        # Group by joint eigenvalue tuple (e_E, e_S, e_R, e_C)
        groups = {}
        for j in range(M):
            v = vecs[:, j]
            tup = tuple(round(float(v @ m @ v), 3) for m in [E_br, S_br, R_oct, C_oct])
            groups[tup] = groups.get(tup, 0) + 1
        print("  JOINT EIGENSPACES (E, S, R_oct, C_oct) in Row basis:")
        for tup, mult in sorted(groups.items()):
            print(f"    (E={tup[0]:5.2f}, S={tup[1]:5.2f}, R={tup[2]:5.2f}, C={tup[3]:5.2f}) : dim = {mult}")

        # Now compute EXACT eigenspace tensor-power rho of the 4-piece identity:
        #   F(T) = E + T*(R_oct - E) + T^2*(C_oct - S) + T^3*S
        # Evaluate the polynomial p_g(T) on each joint eigenspace g!
        print("  Polynomials p_g(T) = E + T(R-E) + T^2(C-S) + T^3*S on each eigenspace:")
        supp_dims = []
        for tup, mult in sorted(groups.items()):
            eE, eS, eR, eC = tup
            coeffs = [eE, eR - eE, eC - eS, eS]
            supp = [d for d, c in enumerate(coeffs) if abs(c) > 1e-6]
            print(f"    dim={mult:2d}: coeffs={[round(c,2) for c in coeffs]} -> support={supp}")
            supp_dims.append((mult, min(supp), max(supp)))

        # Compute exact large-deviation eigenspace rho_eig for F(T)^{\otimes t}!!
        # In row basis, coeff of T^D is nonzero on eigenvector with counts (n_g) iff
        #   sum_g n_g * min_g <= D <= sum_g n_g * max_g!
        # Let x_g = n_g / t (sum x_g = 1), alpha = D / t in [0, 3].
        # Rate_row(alpha) = max_{sum x_g min_g <= alpha <= sum x_g max_g} [ H(x) + sum x_g log2(dim_g) ]!
        # By exact row<->col symmetry (E<->S, R<->C), Rate_col(alpha) = Rate_row(3 - alpha)!
        # Optimize via dual (convex optimization over Lagrange multipliers or simplex sampling/exact dual):
        # For fixed alpha: max_{sum x_g min_g <= alpha <= sum x_g max_g} sum x_g log2(dim_g / x_g)
        # Dual: inf_{u >= 0, v >= 0} log2( sum_g dim_g * 2^{u*(alpha - min_g) + v*(max_g - alpha)} )!
        def exact_rate(alpha):
            # 1D check: either unconstrained (max is log2(64)=6), or lower constraint active (u>0, v=0), or upper (u=0, v>0)
            # Check unconstrained mean:
            dims = np.array([x[0] for x in supp_dims], dtype=np.float64)
            mins = np.array([x[1] for x in supp_dims], dtype=np.float64)
            maxs = np.array([x[2] for x in supp_dims], dtype=np.float64)
            p0 = dims / np.sum(dims)
            if np.sum(p0 * mins) <= alpha <= np.sum(p0 * maxs):
                return math.log2(np.sum(dims))
            best = 1e9
            if alpha < np.sum(p0 * mins):
                # inf_{u >= 0} log2 sum dims * exp(u*(alpha - mins))
                for u in np.linspace(0, 20, 4001):
                    v = np.log(dims) + u * (alpha - mins)
                    mx = np.max(v)
                    val = (mx + np.log(np.sum(np.exp(v - mx)))) / math.log(2)
                    if val < best:
                        best = val
            else:
                for v_par in np.linspace(0, 20, 4001):
                    v = np.log(dims) + v_par * (maxs - alpha)
                    mx = np.max(v)
                    val = (mx + np.log(np.sum(np.exp(v - mx)))) / math.log(2)
                    if val < best:
                        best = val
            return best

        alphas = np.linspace(0.0, 3.0, 151)
        rr = np.array([exact_rate(a) for a in alphas])
        rc = rr[::-1]
        rho_curve = (rr + rc) / (4.0 * math.log2(N))
        wi = int(np.argmax(rho_curve))
        print(f"  => EXACT 4-piece Octonion+Brauer eigenspace rho_eig = {rho_curve[wi]:.5f} (at alpha={alphas[wi]:.2f}, vs 2-piece Octonion eig=0.9006, 3-piece Brauer=0.8860)!")
    else:
        print("  NOTE: R_oct and E_br / S_br do NOT commute! Checking [R_oct, E_br] and [R_oct, S_br]...")
        #Wait: check if a DIFFERENT sign table of Octonions makes E_br commute with R_oct!
        # In eth-paper §2.4, sigma(x, x) = (-1)^{x1+x2+x3} (NOT constant 1!), so v_0(x,y) = [x=y](-1)^{x1+x2+x3}!
        # Let E_signed = v_0 v_0^T (rank 1, exact k=0 component of R_oct!!)!
        E_sig = np.zeros((M, M))
        S_sig = np.zeros((M, M))
        for x in range(N):
            for y in range(N):
                for v in range(N):
                    for u in range(N):
                        if x == y and u == v:
                            E_sig[x*N+y, v*N+u] = sigma(x, x) * sigma(u, u)
                        if x == u and y == v:
                            S_sig[x*N+y, v*N+u] = sigma(x, x) * sigma(y, y)
        print(f"  With signed E_sig = v_0 v_0^T: ||[R_oct, E_sig]|| = {np.linalg.norm(R_oct@E_sig - E_sig@R_oct):.2e}, "
              f"||[R_oct, S_sig]|| = {np.linalg.norm(R_oct@S_sig - S_sig@R_oct):.2e}, "
              f"||[E_sig, S_sig]|| = {np.linalg.norm(E_sig@S_sig - S_sig@E_sig):.2e}")
        # Check rank of R_oct - E_sig!
        D = R_oct - 0.5 * E_sig
        print(f"  R_oct - 0.5*E_sig ranks: row={np.linalg.matrix_rank(D, tol=1e-7)}, col={np.linalg.matrix_rank(to_col_vu(D), tol=1e-7)}")
        D2 = R_oct - E_sig
        print(f"  R_oct - E_sig ranks:     row={np.linalg.matrix_rank(D2, tol=1e-7)}, col={np.linalg.matrix_rank(to_col_vu(D2), tol=1e-7)}")


def test_N4_1_6_16():
    print("\n=== PART 2: HIGH-PRECISION CHECK OF N=4 (1,6,16) & STRUCTURE OF N=4 (3,2,16) ===")
    N = 4
    M = 16
    Cross = make_cross_row(N)

    def proj_rank(A, r):
        U, s, Vh = np.linalg.svd(A, full_matrices=False)
        return (U[:, :r] * s[:r]) @ Vh[:r, :]

    for r0, r1 in [(1, 6), (3, 2)]:
        # Active-copy RAAR with 8000 iters
        rng = np.random.default_rng(7)
        best_err = 1e9
        best_As = None
        for tr in range(10):
            # 3 pieces: A0 (row<=r0), A1 (row<=r1, col<=r1), A2 (col<=r0)
            b0 = Cross / 3 + 0.2 * rng.standard_normal((M, M)) / 4
            b1 = Cross / 3 + 0.2 * rng.standard_normal((M, M)) / 4
            b2 = Cross / 3 + 0.2 * rng.standard_normal((M, M)) / 4
            s0 = b0.copy()
            s1r = b1.copy()
            s1c = b1.copy()
            s2 = b2.copy()
            beta = 0.85 if tr % 2 == 0 else 0.95
            for it in range(6000):
                p0 = proj_rank(s0, r0)
                p1r = proj_rank(s1r, r1)
                p1c = c2r(proj_rank(r2c(s1c, N), r1), N)
                p2 = c2r(proj_rank(r2c(s2, N), r0), N)

                q0 = 2 * p0 - s0
                q1r = 2 * p1r - s1r
                q1c = 2 * p1c - s1c
                q2 = 2 * p2 - s2

                avg1 = 0.5 * (q1r + q1c)
                # ms = [1, 2, 1], sum 1/m = 2.5
                delta = (Cross - (q0 + avg1 + q2)) / 2.5
                z0 = q0 + delta
                z1 = avg1 + 0.5 * delta
                z2 = q2 + delta

                s0 = beta * (s0 + z0 - p0) + (1 - beta) * p0
                s1r = beta * (s1r + z1 - p1r) + (1 - beta) * p1r
                s1c = beta * (s1c + z1 - p1c) + (1 - beta) * p1c
                s2 = beta * (s2 + z2 - p2) + (1 - beta) * p2

                if (it + 1) % 500 == 0:
                    err = math.sqrt(
                        np.linalg.norm(z0 - proj_rank(z0, r0)) ** 2
                        + np.linalg.norm(z1 - proj_rank(z1, r1)) ** 2
                        + np.linalg.norm(r2c(z1, N) - proj_rank(r2c(z1, N), r1)) ** 2
                        + np.linalg.norm(r2c(z2, N) - proj_rank(r2c(z2, N), r0)) ** 2
                    ) / np.linalg.norm(Cross)
                    if err < best_err:
                        best_err = err
                        best_As = [z0.copy(), z1.copy(), z2.copy()]
                    if err < 1e-12:
                        break
            if best_err < 1e-12:
                break
        sv_info = []
        for A in best_As:
            sr = np.linalg.svd(A, compute_uv=False)
            sc = np.linalg.svd(r2c(A, N), compute_uv=False)
            sv_info.append((int(np.sum(sr > 1e-6)), int(np.sum(sc > 1e-6))))
        print(f"  N=4 ({r0},{r1},16): best_err = {best_err:.3e}, verified ranks (row,col) = {sv_info}")
        if best_err < 1e-7:
            # Check singular values of A1!
            sr1 = np.linalg.svd(best_As[1], compute_uv=False)
            sc1 = np.linalg.svd(r2c(best_As[1], N), compute_uv=False)
            print(f"    A1 row SVs[:8] = {np.round(sr1[:8], 5)}")
            print(f"    A1 col SVs[:8] = {np.round(sc1[:8], 5)}")


def test_fermion_exact_N8_and_crossover():
    print("\n=== PART 3: EXACT F_p RANKS OF d-FERMION NS VOA AT N=8 (d=4, E2=3) ===")
    import importlib.util
    spec = importlib.util.spec_from_file_location(
        "fvoa", os.path.join(os.path.dirname(os.path.abspath(__file__)), "door-b-fermion-voa-exact.py")
    )
    fvoa = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(fvoa)
    fvoa.verify_fermion_voa_exact(d=4, e2=3)  # N = C(4,3) + 4 = 8 states (lambda = 3.000 bits!)

    print("\n=== PART 4: HONEST CHECKERBOARD K_{A,A} (S=2n) CROSSOVER: d-FERMION NS VOA vs 1-BOSON VOA ===")
    # Compute 1-level and 2-level exponents WITH exact piece-enumeration overhead on Checkerboard K_{A,A}!
    # Compare at lambda = 16, 32, 64, 128 bits:
    data = [
        # (lam, rho_1boson, pcs_1boson, rho_ferm, pcs_ferm, d_ferm)
        (16,  0.88811,  177, 0.79128,  17, 16),
        (32,  0.81422,  513, 0.74988,  27, 32),
        (64,  0.77263, 1669, 0.73208,  91, 32),
        (128, 0.74614, 5837, 0.72151, 223, 48),
    ]
    print("  lam | g=12 piece-ovh/S (1B vs Ferm) | 1-lvl e1 (1B vs Ferm) | 2-lvl exp/n (1B vs Ferm, S=2n, e0=0.50)")
    g = 12
    for lam, r1, p1, rf, pf, df in data:
        # On g x g checkerboard: R_act = g^2(g-1)^2 / 8, S = A^2 * lam = (g^4/4) * lam
        # piece_ovh / S = (R_act * log2(pcs)) / S = ((g-1)^2 / (2*g^2)) * (log2(pcs) / lam)
        # Wait: check factor: R_act / A^2 = (g^2(g-1)^2/8) / (g^4/4) = (g-1)^2 / (2 g^2)!
        ov1 = ((g - 1) ** 2 / (2 * g * g)) * (math.log2(p1) / lam)
        ovf = ((g - 1) ** 2 / (2 * g * g)) * (math.log2(pf) / lam)
        # Asymptotic 2-level exponent on S = 2n with e0 = 0.50 (VE) ignoring balancing slack:
        # 1-level factor = rho * (g-1)/(g+1) + 1/(g+1), plus piece overhead per level
        e0 = 0.50
        f1 = (r1 * (g - 1) + 1) / (g + 1)
        ff = (rf * (g - 1) + 1) / (g + 1)
        exp2_1b = 2.0 * (e0 * f1 * f1 + ov1 * (1 + f1))
        exp2_f = 2.0 * (e0 * ff * ff + ovf * (1 + ff))
        print(
            f"  {lam:3d} | {ov1:.5f} vs {ovf:.5f} ({ov1/ovf:4.2f}x) | "
            f"{e0*f1+ov1:.4f} vs {e0*ff+ovf:.4f} | {exp2_1b:.4f}n vs {exp2_f:.4f}n (target <0.50n)"
        )


if __name__ == "__main__":
    test_octonion_brauer_eigenspace()
    test_N4_1_6_16()
    test_fermion_exact_N8_and_crossover()
