"""
Direct numerical search over R and C for GENUINELY SIMULTANEOUS 3-way crossings:
  1. T_cube at N = 2 (16x16 across cuts X, Y, Z):
     Test 2-simplex corner + center and corner + edge profiles that were NOT tested before:
       - 4-piece: (16, 1, 1) + (1, 16, 1) + (1, 1, 16) + (r, r, r) for r = 1..12
       - 6-piece: (16, 1, 1)x3 + (r_e, r_e, 1)x3 (3 corners + 3 edges!)
       - 7-piece: (16, 1, 1)x3 + (r_e, r_e, 1)x3 + (r_c, r_c, r_c)
       - Also check if ANY profile beats Gibbs rho < 1.0 (or < 0.7071)!
  2. T_3 at N = 3 (27x27 across cuts X, Y, Z, W):
     Test 4-piece symmetric (r1, r2, r2, r2) and 3-piece across 3 cuts (X, Y, Z) over R and C!
  3. Direct test of the 3-domain rational function F(x,y,z) = (xy+yz+zx)^H f_{X,Y,Z} ansatz
     at degree S = 2, 3, 4 on N = 2 (checking exact rank bounds of pieces Q_{a,b,c})!
"""

import math
import numpy as np


def proj_rank(M, r):
    if r <= 0:
        return np.zeros_like(M)
    if r >= min(M.shape):
        return M.copy()
    U, s, Vh = np.linalg.svd(M, full_matrices=False)
    return (U[:, :r] * s[:r]) @ Vh[:r, :]


def search_tcube_N2_simplex():
    print("=== PART 1: SIMULTANEOUS 2-SIMPLEX PROFILES ON T_cube AT N = 2 (16x16 CUTS) ===")
    T = np.zeros((2,) * 8, dtype=np.float64)
    for a in range(2):
        for b in range(2):
            for c in range(2):
                for d in range(2):
                    T[a, b, c, d, a, b, c, d] = 1.0

    def fX(A): return A.reshape(16, 16)
    def uX(M): return M.reshape((2,) * 8)
    def fY(A): return A.transpose(0, 1, 6, 7, 4, 5, 2, 3).reshape(16, 16)
    def uY(M): return M.reshape((2,) * 8).transpose(0, 1, 6, 7, 4, 5, 2, 3)
    def fZ(A): return A.transpose(0, 5, 2, 7, 4, 1, 6, 3).reshape(16, 16)
    def uZ(M): return M.reshape((2,) * 8).transpose(0, 5, 2, 7, 4, 1, 6, 3)
    FL = [fX, fY, fZ]
    UF = [uX, uY, uZ]

    def run_raar(targets, is_complex=False, max_iter=2000, trials=6, tol=1e-5, seed=42):
        rng = np.random.default_rng(seed)
        dtype = np.complex128 if is_complex else np.float64
        T0 = T.astype(dtype)
        k = len(targets)
        active = [[c for c in range(3) if targets[s][c] < 16] for s in range(k)]
        ms = [max(1, len(a)) for a in active]
        inv_m = sum(1.0 / m for m in ms)

        def rt():
            if is_complex:
                return (rng.standard_normal((2,) * 8) + 1j * rng.standard_normal((2,) * 8)) / math.sqrt(32)
            return rng.standard_normal((2,) * 8) / 4.0

        best_err = 1e9
        best_As = None
        for tr in range(trials):
            state = []
            for s in range(k):
                base = T0 / k + 0.25 * rt()
                entry = {c: base + 0.05 * rt() for c in active[s]}
                if not entry:
                    entry[-1] = base
                state.append(entry)
            beta = 0.85 if tr % 2 == 0 else 0.95
            for it in range(max_iter):
                A1 = [{c: UF[c](proj_rank(FL[c](state[s][c]), targets[s][c])) if c >= 0 else state[s][c].copy()
                       for c in state[s]} for s in range(k)]
                R1 = [{c: 2 * A1[s][c] - state[s][c] for c in state[s]} for s in range(k)]
                avgs = [sum(R1[s].values()) / len(R1[s]) for s in range(k)]
                delta = (T0 - sum(avgs)) / inv_m
                Zs = [avgs[s] + delta / ms[s] for s in range(k)]
                state = [{c: beta * (state[s][c] + Zs[s] - A1[s][c]) + (1 - beta) * A1[s][c] for c in state[s]} for s in range(k)]
                if (it + 1) % 200 == 0:
                    esq = sum(np.linalg.norm(FL[c](Zs[s]) - proj_rank(FL[c](Zs[s]), targets[s][c])) ** 2
                              for s in range(k) for c in active[s])
                    err = float(math.sqrt(esq) / np.linalg.norm(T0))
                    if err < best_err:
                        best_err = err
                        best_As = [z.copy() for z in Zs]
                    if err < tol:
                        return True, err, best_As
        return best_err < tol, best_err, best_As

    # Test 4-piece: 3 corners (16,1,1), (1,16,1), (1,1,16) + 1 center (r, r, r)!
    print("\n--- 4-piece: (16,1,1)+(1,16,1)+(1,1,16)+(r,r,r) ---")
    for r in [2, 4, 6, 7, 8, 9, 10]:
        targets = [(16, 1, 1), (1, 16, 1), (1, 1, 16), (r, r, r)]
        ok_r, err_r, As_r = run_raar(targets, is_complex=False, max_iter=2000, trials=6)
        ok_c, err_c, As_c = (True, err_r, As_r) if ok_r else run_raar(targets, is_complex=True, max_iter=2000, trials=4)
        if ok_r or ok_c:
            As = As_r if ok_r else As_c
            fld = "R" if ok_r else "C"
            rks = [tuple(int(np.sum(np.linalg.svd(FL[c](A), compute_uv=False) > 1e-4)) for c in range(3)) for A in As]
            rho_s = max(sum(math.log2(x) for x in rk) / 12.0 for rk in rks)
            g_sum = sum((rk[0] * rk[1] * rk[2]) ** (1 / 3) for rk in rks)
            rho_g = math.log2(g_sum) / 4.0
            print(f"  r={r:2d} ({fld}): FOUND! err={min(err_r,err_c):.1e} ranks={rks} | single_rho={rho_s:.4f} | Gibbs_rho={rho_g:.4f}")
        else:
            print(f"  r={r:2d}: failed (R={err_r:.2e}, C={err_c:.2e})")

    # Test 6-piece: 3 corners + 3 edge midpoints (re, re, 1) cyc!
    print("\n--- 6-piece: (16,1,1)x3 + (re,re,1)x3 (corners + edges) ---")
    for re in [2, 3, 4, 5, 6]:
        targets = [(16, 1, 1), (1, 16, 1), (1, 1, 16), (re, re, 1), (re, 1, re), (1, re, re)]
        ok, err, As = run_raar(targets, is_complex=False, max_iter=2500, trials=6)
        if ok:
            rks = [tuple(int(np.sum(np.linalg.svd(FL[c](A), compute_uv=False) > 1e-4)) for c in range(3)) for A in As]
            rho_s = max(sum(math.log2(x) for x in rk) / 12.0 for rk in rks)
            g_sum = sum((rk[0] * rk[1] * rk[2]) ** (1 / 3) for rk in rks)
            rho_g = math.log2(g_sum) / 4.0
            print(f"  re={re}: FOUND! err={err:.1e} ranks={rks} | single_rho={rho_s:.4f} | Gibbs_rho={rho_g:.4f}")
        else:
            print(f"  re={re}: failed (err={err:.2e})")

    # Test 3-piece pure edge-midpoints (re, re, 16) already tested (found re=4); what about (re, re, r3) with r3 < 16?
    print("\n--- 3-piece symmetric (r1, r2, r3) cyc with r3 < 16 on T_cube N=2 ---")
    for r1, r2, r3 in [(4, 4, 12), (4, 4, 8), (3, 4, 12), (2, 6, 12), (3, 6, 10), (4, 6, 8), (5, 5, 8)]:
        targets = [(r1, r2, r3), (r3, r1, r2), (r2, r3, r1)]
        ok, err, As = run_raar(targets, is_complex=False, max_iter=2000, trials=5)
        if ok:
            rks = [tuple(int(np.sum(np.linalg.svd(FL[c](A), compute_uv=False) > 1e-4)) for c in range(3)) for A in As]
            rho_s = max(sum(math.log2(x) for x in rk) / 12.0 for rk in rks)
            g_sum = sum((rk[0] * rk[1] * rk[2]) ** (1 / 3) for rk in rks)
            rho_g = math.log2(g_sum) / 4.0
            print(f"  ({r1},{r2},{r3}): FOUND! err={err:.1e} ranks={rks} | single_rho={rho_s:.4f} | Gibbs_rho={rho_g:.4f}")
        else:
            print(f"  ({r1},{r2},{r3}): failed (err={err:.2e})")


def search_T3_N3():
    print("\n=== PART 2: 3-WAY T_3 AT N = 3 (27x27 CUTS ACROSS X, Y, Z, W) ===")
    N = 3
    M = 27
    T3 = np.zeros((N,) * 6, dtype=np.float64)
    for a in range(N):
        for b in range(N):
            for c in range(N):
                T3[a, b, c, a, b, c] = 1.0

    def fX(A): return A.reshape(M, M)
    def uX(B): return B.reshape((N,) * 6)
    def fY(A): return A.transpose(0, 1, 5, 3, 4, 2).reshape(M, M)
    def uY(B): return B.reshape((N,) * 6).transpose(0, 1, 5, 3, 4, 2)
    def fZ(A): return A.transpose(0, 4, 2, 3, 1, 5).reshape(M, M)
    def uZ(B): return B.reshape((N,) * 6).transpose(0, 4, 2, 3, 1, 5)
    def fW(A): return A.transpose(0, 4, 5, 3, 1, 2).reshape(M, M)
    def uW(B): return B.reshape((N,) * 6).transpose(0, 4, 5, 3, 1, 2)
    FL = [fX, fY, fZ, fW]
    UF = [uX, uY, uZ, uW]

    def run_t3(targets, n_cuts=4, max_iter=1500, trials=4, tol=1e-4, seed=7):
        rng = np.random.default_rng(seed)
        k = len(targets)
        active = [[c for c in range(n_cuts) if targets[s][c] < M] for s in range(k)]
        ms = [max(1, len(a)) for a in active]
        inv_m = sum(1.0 / m for m in ms)
        best_err = 1e9
        best_As = None
        for tr in range(trials):
            state = []
            for s in range(k):
                base = T3 / k + 0.2 * rng.standard_normal((N,) * 6) / math.sqrt(M)
                entry = {c: base + 0.05 * rng.standard_normal((N,) * 6) / math.sqrt(M) for c in active[s]}
                if not entry:
                    entry[-1] = base
                state.append(entry)
            beta = 0.85 if tr % 2 == 0 else 0.95
            for it in range(max_iter):
                A1 = [{c: UF[c](proj_rank(FL[c](state[s][c]), targets[s][c])) if c >= 0 else state[s][c].copy()
                       for c in state[s]} for s in range(k)]
                R1 = [{c: 2 * A1[s][c] - state[s][c] for c in state[s]} for s in range(k)]
                avgs = [sum(R1[s].values()) / len(R1[s]) for s in range(k)]
                delta = (T3 - sum(avgs)) / inv_m
                Zs = [avgs[s] + delta / ms[s] for s in range(k)]
                state = [{c: beta * (state[s][c] + Zs[s] - A1[s][c]) + (1 - beta) * A1[s][c] for c in state[s]} for s in range(k)]
                if (it + 1) % 250 == 0:
                    esq = sum(np.linalg.norm(FL[c](Zs[s]) - proj_rank(FL[c](Zs[s]), targets[s][c])) ** 2
                              for s in range(k) for c in active[s])
                    err = float(math.sqrt(esq) / np.linalg.norm(T3))
                    if err < best_err:
                        best_err = err
                        best_As = [z.copy() for z in Zs]
                    if err < tol:
                        return True, err, best_As
        return best_err < tol, best_err, best_As

    # Check 4-cut PT-rank of T_3 at N=3 (theoretical N^{sqrt(3)} = 3^{1.732} = 6.70!)
    # If (r, 27, 27, 27) x 4 exists, PT-rank <= 4*r!
    print("  Testing 4-cut PT-rank (r,27,27,27)x4 on T_3 at N=3 (note 3^sqrt(3)=6.70, 3^sqrt(2)=4.73):")
    for r in [2, 3, 4, 5, 6]:
        targets = [(r, 27, 27, 27), (27, r, 27, 27), (27, 27, r, 27), (27, 27, 27, r)]
        ok, err, As = run_t3(targets, n_cuts=4)
        if ok:
            rks = [tuple(int(np.sum(np.linalg.svd(FL[c](A), compute_uv=False) > 1e-3)) for c in range(4)) for A in As]
            rho_s = max(sum(math.log2(x) for x in rk) / (12 * math.log2(3)) for rk in rks)
            g_sum = sum((rk[0] * rk[1] * rk[2] * rk[3]) ** 0.25 for rk in rks)
            rho_g = math.log2(g_sum) / (3 * math.log2(3))
            print(f"    r={r}: FOUND! err={err:.1e} ranks={rks} | single_rho={rho_s:.4f} | Gibbs_rho={rho_g:.4f}")
        else:
            print(f"    r={r}: failed (err={err:.2e})")

    # Also test 3-cut (r, r, 27) cyc on T_3 at N=3!
    print("  Testing 3-cut (r,r,27) cyc on T_3 at N=3:")
    for r in [4, 5, 6, 7, 8, 9]:
        targets = [(r, r, 27), (27, r, r), (r, 27, r)]
        ok, err, As = run_t3(targets, n_cuts=3)
        if ok:
            rks = [tuple(int(np.sum(np.linalg.svd(FL[c](A), compute_uv=False) > 1e-3)) for c in range(3)) for A in As]
            rho_s = max(sum(math.log2(x) for x in rk) / (9 * math.log2(3)) for rk in rks)
            g_sum = sum((rk[0] * rk[1] * rk[2]) ** (1 / 3) for rk in rks)
            rho_g = math.log2(g_sum) / (3 * math.log2(3))
            print(f"    r={r}: FOUND! err={err:.1e} ranks={rks} | single_rho={rho_s:.4f} | Gibbs_rho={rho_g:.4f}")
        else:
            print(f"    r={r}: failed (err={err:.2e})")


if __name__ == "__main__":
    search_tcube_N2_simplex()
    search_T3_N3()
