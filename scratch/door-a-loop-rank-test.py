# Exact Small-n K_4 Loop Tensor-Network Bond-Dimension Test (ALS / L-BFGS Optimization):
# Tests empirically whether a non-bipartite K_4 tensor network with arbitrary real/complex weights
# can saturate the bipartition cut-rank floor for:
#   1. Tier-3 C_bal(N) and d(N) at n=8 (4 nodes holding 2 bits of N each -> 4x4x4x4 tensor, 256 entries)
#      - Bipartition 2-vs-2 cut rank is 16 = 2^4 => 4 crossing edges need D >= 2 (S = 6 bits = 0.75n)
#      - Parameter count at D=2: 4 * (4 * 2^3) = 128 < 256! Check D = 2, 3, 4!
#   2. Tier-2 D(p, N) at n=6 (p in [1..7], N = p*q < 64; 4 nodes: p0(2b), p1(1b), N_lo(3b), N_hi(3b) or even/odd)
#      - Compare achievable S = sum log2(D_e) against bipartition LP floor and 2.00n!

import math
import numpy as np

def contract_k4(T0, T1, T2, T3):
    """
    Contract K_4 tensor network with 6 internal edges:
      e01 (0-1), e02 (0-2), e03 (0-3), e12 (1-2), e13 (1-3), e23 (2-3)
    Tensor index orders:
      T0: (x0, e01, e02, e03)
      T1: (x1, e01, e12, e13)
      T2: (x2, e02, e12, e23)
      T3: (x3, e03, e13, e23)
    Returns 4-tensor Y[x0, x1, x2, x3].
    """
    return np.einsum("aijk,bilm,cjln,dkmn->abcd", T0, T1, T2, T3, optimize=True)

def fit_k4_als(target, dims, n_restarts=4, n_iters=80, seed=42):
    """Alternating Least Squares (exact linear solve per vertex!) for K_4 tensor network."""
    rng = np.random.default_rng(seed)
    d01, d02, d03, d12, d13, d23 = dims
    s0, s1, s2, s3 = target.shape
    target_norm = float(np.linalg.norm(target))
    best_rel = float("inf")

    for restart in range(n_restarts):
        T0 = rng.normal(0, 0.5, (s0, d01, d02, d03))
        T1 = rng.normal(0, 0.5, (s1, d01, d12, d13))
        T2 = rng.normal(0, 0.5, (s2, d02, d12, d23))
        T3 = rng.normal(0, 0.5, (s3, d03, d13, d23))

        for it in range(n_iters):
            reg = 1e-10
            # Solve for T0: Y[a,b,c,d] = sum_{i,j,k} T0[a,i,j,k] * E0[b,c,d, i,j,k]
            E0 = np.einsum("bilm,cjln,dkmn->bcdijk", T1, T2, T3, optimize=True)
            A0 = E0.reshape(s1 * s2 * s3, d01 * d02 * d03)
            B0 = target.reshape(s0, s1 * s2 * s3).T  # (s1*s2*s3, s0)
            # Normal equations with tiny ridge for stability
            G0 = A0.T @ A0 + reg * np.eye(A0.shape[1])
            X0 = np.linalg.solve(G0, A0.T @ B0)  # (d01*d02*d03, s0)
            T0 = X0.T.reshape(s0, d01, d02, d03)

            # Solve for T1: Y[a,b,c,d] = sum_{i,l,m} T1[b,i,l,m] * E1[a,c,d, i,l,m]
            E1 = np.einsum("aijk,cjln,dkmn->acdilm", T0, T2, T3, optimize=True)
            A1 = E1.reshape(s0 * s2 * s3, d01 * d12 * d13)
            B1 = target.transpose(0, 2, 3, 1).reshape(s0 * s2 * s3, s1)
            G1 = A1.T @ A1 + reg * np.eye(A1.shape[1])
            X1 = np.linalg.solve(G1, A1.T @ B1)
            T1 = X1.T.reshape(s1, d01, d12, d13)

            # Solve for T2: Y[a,b,c,d] = sum_{j,l,n} T2[c,j,l,n] * E2[a,b,d, j,l,n]
            E2 = np.einsum("aijk,bilm,dkmn->abdjln", T0, T1, T3, optimize=True)
            A2 = E2.reshape(s0 * s1 * s3, d02 * d12 * d23)
            B2 = target.transpose(0, 1, 3, 2).reshape(s0 * s1 * s3, s2)
            G2 = A2.T @ A2 + reg * np.eye(A2.shape[1])
            X2 = np.linalg.solve(G2, A2.T @ B2)
            T2 = X2.T.reshape(s2, d02, d12, d23)

            # Solve for T3: Y[a,b,c,d] = sum_{k,m,n} T3[d,k,m,n] * E3[a,b,c, k,m,n]
            E3 = np.einsum("aijk,bilm,cjln->abckmn", T0, T1, T2, optimize=True)
            A3 = E3.reshape(s0 * s1 * s2, d03 * d13 * d23)
            B3 = target.reshape(s0 * s1 * s2, s3)
            G3 = A3.T @ A3 + reg * np.eye(A3.shape[1])
            X3 = np.linalg.solve(G3, A3.T @ B3)
            T3 = X3.T.reshape(s3, d03, d13, d23)

            if it % 20 == 19:
                pred = contract_k4(T0, T1, T2, T3)
                rel = float(np.linalg.norm(pred - target)) / target_norm
                if rel < 1e-7:
                    return rel
        pred = contract_k4(T0, T1, T2, T3)
        rel = float(np.linalg.norm(pred - target)) / target_norm
        if rel < best_rel:
            best_rel = rel
    return best_rel

def extract_bits(val, positions):
    out = 0
    for idx, pos in enumerate(positions):
        if (val >> pos) & 1:
            out |= (1 << idx)
    return out

print("=== PART 1: EXACT K_4 LOOP BOND DIMENSION FOR TIER-3 C_bal(N) AND d(N) AT n=8 (4x4x4x4) ===")
n = 8
N_lim = 1 << n
c_bal = np.zeros(N_lim, dtype=np.float64)
for p in range(8, 16):
    for q in range(8, 16):
        c_bal[p * q] += 1.0
d_all = np.zeros(N_lim, dtype=np.float64)
for d in range(1, N_lim):
    for m in range(d, N_lim, d):
        d_all[m] += 1.0

# Split 8 bits into 4 interleaved 2-bit vertices: {0,4}, {1,5}, {2,6}, {3,7}
pos4 = [[0, 4], [1, 5], [2, 6], [3, 7]]
for name, arr in [("C_bal(N) [n=8, interleaved]", c_bal), ("d(N) [n=8, interleaved]", d_all)]:
    T = np.zeros((4, 4, 4, 4), dtype=np.float64)
    for N in range(N_lim):
        i0, i1, i2, i3 = [extract_bits(N, p) for p in pos4]
        T[i0, i1, i2, i3] = arr[N]
    # Check exact 2-vs-2 bipartition matrix ranks
    r01 = np.linalg.matrix_rank(T.reshape(16, 16))
    r02 = np.linalg.matrix_rank(T.transpose(0, 2, 1, 3).reshape(16, 16))
    r03 = np.linalg.matrix_rank(T.transpose(0, 3, 1, 2).reshape(16, 16))
    print(f"\n  Target: {name} | 2-vs-2 ranks = ({r01}, {r02}, {r03}) (bipartition cut-rank LB => D >= 2, S >= 6.0b = 0.75n)")
    for D in [2, 3, 4]:
        dims = (D, D, D, D, D, D)
        S_bits = 6 * math.log2(D)
        params = 4 * (4 * (D ** 3))
        rel = fit_k4_als(T, dims, n_restarts=5, n_iters=120, seed=100 + D)
        print(
            f"    D={D} (S={S_bits:5.2f}b, S/n={S_bits/n:.4f}, params={params:4d} vs 256): "
            f"best rel L2 error = {rel:.3e} {'[EXACT FIT!]' if rel < 1e-5 else '[OBSTRUCTED]'}"
        )

print("\n=== PART 2: EXACT K_4 LOOP BOND DIMENSION FOR TIER-2 D(p, N) AT n=6 (p in [1..7], N < 64) ===")
# 4 vertices: v0 = p_lo (2 bits, dim 4), v1 = p_hi (1 bit, dim 2), v2 = N_even (3 bits, dim 8), v3 = N_odd (3 bits, dim 8)
# Total external bits = 2 + 1 + 3 + 3 = 9 = 1.50 * 6!
T_D = np.zeros((4, 2, 8, 8), dtype=np.float64)
for p in range(1, 8):
    for q in range(1, 8):
        N = p * q
        T_D[p & 3, p >> 2, extract_bits(N, [0, 2, 4]), extract_bits(N, [1, 3, 5])] = 1.0

# Exact bipartition ranks of T_D:
r_p_N = np.linalg.matrix_rank(T_D.reshape(8, 64))
r_bal1 = np.linalg.matrix_rank(T_D.transpose(0, 2, 1, 3).reshape(32, 16))
r_bal2 = np.linalg.matrix_rank(T_D.transpose(0, 3, 1, 2).reshape(32, 16))
print(f"  Target: D(p, N) [n=6, shape (4,2,8,8), 49 ones] | ranks: (p|N)={r_p_N}, (p0,N0|p1,N1)={r_bal1}, (p0,N1|p1,N0)={r_bal2}")
for label, dims in [
    ("Uniform D=2 (S=6.00b = 1.00n)", (2, 2, 2, 2, 2, 2)),
    ("Asym (1,2,2,2,2,4) (S=6.00b = 1.00n)", (1, 2, 2, 2, 2, 4)),
    ("Asym (2,2,2,2,2,4) (S=7.00b = 1.17n)", (2, 2, 2, 2, 2, 4)),
    ("Asym (2,3,3,2,2,4) (S=8.17b = 1.36n)", (2, 3, 3, 2, 2, 4)),
    ("Uniform D=3 (S=9.51b = 1.58n)", (3, 3, 3, 3, 3, 3)),
    ("Asym (2,4,4,2,2,4) (S=9.00b = 1.50n)", (2, 4, 4, 2, 2, 4)),
    ("Asym (1,4,4,2,2,8) (S=9.00b = 1.50n)", (1, 4, 4, 2, 2, 8)),
]:
    S_bits = sum(math.log2(d) for d in dims)
    rel = fit_k4_als(T_D, dims, n_restarts=5, n_iters=120, seed=200)
    print(
        f"    {label:38s}: S={S_bits:5.2f}b (S/n={S_bits/6:.4f}) | "
        f"best rel L2 error = {rel:.3e} {'[EXACT FIT!]' if rel < 1e-5 else '[OBSTRUCTED]'}"
    )
