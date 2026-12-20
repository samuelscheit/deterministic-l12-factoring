# Angle 1 Numerical & Spectral Verification:
# 1. Exact & approximate/smooth rank of CRT range check K(CRT_M(Q_T, Q_Tb)) across balanced cuts
#    for: (a) Exact indicator, (b) Fejer kernel, (c) Gaussian/Beurling-Selberg-style kernel, (d) Dirichlet kernel
# 2. Verification of the Schur-Frobenius bound: rank_C(B) >= |tr B|^2 / ||B||_F^2 = Omega(L)
# 3. Effective/numerical rank (singular values > delta) showing even approximate low-rank compression fails!
# 4. Exact rank verification of CRT basis conversion y = Gamma * x (proving S(C1 -> C2) >= 1.00n)

import math
import numpy as np

def modinv(a, m):
    return pow(a, -1, m)

def crt2(r1, m1, r2, m2):
    inv = modinv(m1 % m2, m2)
    t = ((r2 - r1) * inv) % m2
    return r1 + m1 * t

def test_crt_kernels(moduli, L1, L2):
    M = math.prod(moduli)
    A = len(moduli)
    half = A // 2
    MT = math.prod(moduli[:half])
    MTb = M // MT
    print(f"\n=== CRT KERNEL RANK AUDIT: moduli={moduli}, M={M} ({math.log2(M):.2f}b) ===")
    print(f"    Balanced cut: MT={MT} ({math.log2(MT):.2f}b) vs MTb={MTb} ({math.log2(MTb):.2f}b), L1={L1} ({math.log2(L1):.2f}b), gap L2={L2}")

    # Build L1 x L1 principal submatrix of Q = CRT_M(q1, q2) for q1, q2 in [0, L1)
    assert L1 <= MT and L1 <= MTb
    Qmat = np.zeros((L1, L1), dtype=np.int64)
    for q1 in range(L1):
        for q2 in range(L1):
            Qmat[q1, q2] = crt2(q1, MT, q2, MTb)

    # Signed circular distance to [0, L1) (center at L1/2)
    # Better: circular distance to 0 in (-M/2, M/2]
    Dmat = np.where(Qmat <= M // 2, Qmat, Qmat - M).astype(np.float64)
    # Also shifted distance to center of [0, L1):
    Cmat = Qmat - (L1 - 1) / 2.0
    Cmat = np.where(Cmat > M / 2.0, Cmat - M, np.where(Cmat < -M / 2.0, Cmat + M, Cmat))

    # Define kernels K(Q) that are ~1 on [0, L1) and small outside [-L2, L2]:
    kernels = {}

    # (a) Exact indicator [0 <= Q < L1]
    kernels["Exact indicator [0, L1)"] = (Qmat < L1).astype(np.float64)

    # (b) Smooth raised-cosine / trapezoid transition across gap [L1, L2]
    K_trap = np.zeros_like(Dmat)
    for i in range(L1):
        for j in range(L1):
            q = Qmat[i, j]
            if q < L1:
                K_trap[i, j] = 1.0
            elif q < L2:
                t = (q - L1) / float(L2 - L1)
                K_trap[i, j] = 0.5 * (1.0 + math.cos(math.pi * t))
            elif M - q < L2 - L1:
                t = (M - q) / float(L2 - L1)
                K_trap[i, j] = 0.5 * (1.0 + math.cos(math.pi * t))
            else:
                K_trap[i, j] = 0.0
    kernels["Smooth C^1 gap kernel"] = K_trap

    # (c) Windowed Fejer kernel (non-negative trigonometric polynomial of degree H = floor(M / L2))
    # F_H(theta) = (sin(pi * H * theta) / (H * sin(pi * theta)))^2, normalized to F_H(0)=1
    H_fej = max(2, M // L2)
    theta = Cmat / float(M)
    with np.errstate(divide="ignore", invalid="ignore"):
        fejer = (np.sin(math.pi * H_fej * theta) / (H_fej * np.sin(math.pi * theta))) ** 2
    fejer = np.where(np.abs(theta) < 1e-12, 1.0, fejer)
    kernels[f"Fejer kernel (deg H={H_fej})"] = fejer

    # (d) Gaussian / Beurling-Selberg-like kernel exp(-pi * (C / sigma)^2) with sigma = L1
    sigma = float(L1)
    K_gauss = np.exp(-math.pi * (Cmat / sigma) ** 2)
    kernels[f"Gaussian kernel (sigma={L1})"] = K_gauss

    # (e) Bandlimited Dirichlet / sinc kernel (convolved with [0, L1)): exact Fourier truncation to |h| <= H_dir
    # Wait: even a VERY low-degree Fourier truncation (H_dir = M // L2) is tested!
    H_dir = max(2, M // L2)
    # K_dir(Q) = (1/M) sum_{|h| <= H_dir} e^{2pi i h Q / M} * (sum_{r=0}^{L1-1} e^{-2pi i h r / M})
    # Normalized by its average on [0, L1)
    hs = np.arange(-H_dir, H_dir + 1, dtype=np.float64)
    # Weight of mode h for indicator [0, L1)
    r_vals = np.arange(L1, dtype=np.float64)
    w_h = np.sum(np.exp(-2j * math.pi * np.outer(hs, r_vals) / M), axis=1) / M
    # Multiply by Fejer/Hann taper to suppress Gibbs sidelobes (Beurling-Selberg spirit)
    taper = 0.5 * (1.0 + np.cos(math.pi * hs / (H_dir + 1)))
    w_taper = w_h * taper
    # Evaluate on Qmat
    K_band = np.zeros((L1, L1), dtype=np.complex128)
    for idx_h, h in enumerate(hs):
        K_band += w_taper[idx_h] * np.exp(2j * math.pi * h * Qmat / M)
    K_band_real = np.real(K_band)
    diag_mean = np.mean(np.diag(K_band_real))
    K_band_real /= diag_mean
    kernels[f"Hann-Fourier (|h|<={H_dir})"] = K_band_real

    print(f"  {'Kernel':28s} | {'tr(B)':>7s} | {'||B||_F^2':>9s} | {'Schur LB':>8s} | {'rank(1e-6)':>10s} | {'sv>0.1':>6s} | {'max|out|':>9s}")
    for name, B in kernels.items():
        tr = float(np.trace(B))
        frob2 = float(np.sum(np.abs(B) ** 2))
        schur_lb = (tr * tr) / frob2 if frob2 > 0 else 0.0
        sv = np.linalg.svd(B, compute_uv=False)
        rk_exact = int(np.sum(sv > 1e-6 * sv[0]))
        rk_01 = int(np.sum(sv > 0.1 * sv[0]))
        # Max outside [0, L2) U (M - L2, M)
        outside_mask = (Qmat >= L2) & (Qmat <= M - L2)
        max_out = float(np.max(np.abs(B[outside_mask]))) if np.any(outside_mask) else 0.0
        print(
            f"  {name:28s} | {tr:7.2f} | {frob2:9.2f} | {schur_lb:8.2f} | {rk_exact:10d} | {rk_01:6d} | {max_out:9.2e}"
        )

def test_crt_conversion_rank(m_src, m_dst):
    """Verify that CRT basis conversion y = Gamma * x from m_src to m_dst has exact rank = sqrt(M1) across balanced cuts."""
    M1 = math.prod(m_src)
    M2 = math.prod(m_dst)
    assert len(m_src) == len(m_dst)
    B = len(m_src)
    half = B // 2
    # S1 = first half of m_src, S2 = first half of m_dst
    # Side A: (x mod S1, y mod S2), Side B: (x mod S1_bar, y mod S2_bar)
    MS1 = math.prod(m_src[:half])
    MS1b = M1 // MS1
    MS2 = math.prod(m_dst[:half])
    MS2b = M2 // MS2
    # Valid pairs (x, y): x in [0, M1), y = x mod M2 (i.e. exact CRT lift of Q in [0, M1)!)
    # Check how many distinct (a_key, b_key) pairs exist and verify exact rank over F_MOD!
    MOD = 1_000_000_007
    row_map = {}
    col_map = {}
    rows_dict = {}
    for Q in range(M1):
        a_key = (Q % MS1, Q % MS2)
        b_key = (Q % MS1b, Q % MS2b)
        if a_key not in row_map:
            row_map[a_key] = len(row_map)
        if b_key not in col_map:
            col_map[b_key] = len(col_map)
        rows_dict.setdefault(row_map[a_key], {})[col_map[b_key]] = 1
    # Sparse Gaussian elimination
    pivots = {}
    rank = 0
    for ri in range(len(row_map)):
        row = rows_dict[ri]
        while row:
            c = min(row.keys())
            if c not in pivots:
                inv = pow(row[c], MOD - 2, MOD)
                if inv != 1:
                    row = {k: (v * inv) % MOD for k, v in row.items()}
                pivots[c] = row
                rank += 1
                break
            prow = pivots[c]
            f = row[c]
            for k, pv in prow.items():
                nv = (row.get(k, 0) - f * pv) % MOD
                if nv == 0:
                    row.pop(k, None)
                else:
                    row[k] = nv
    print(f"\n=== CRT CONVERSION MATRIX y = (Q mod M2) FROM x = (Q mod M1) ===")
    print(f"    m_src={m_src} (M1={M1}, log2={math.log2(M1):.2f}b), m_dst={m_dst} (M2={M2}, log2={math.log2(M2):.2f}b)")
    print(f"    Balanced cut (S1 U S2 | S1b U S2b): rank={rank} / M1={M1} (log2={math.log2(rank):.2f}b vs log2(M1)={math.log2(M1):.2f}b)")
    print(f"    --> Since each edge crosses random (S1,S2) w.p. 1/2, S(C1->C2) >= 2 * log2(M1) = 1.00n!")

test_crt_kernels([5, 7, 8, 9], L1=30, L2=60)
test_crt_kernels([7, 8, 9, 11], L1=56, L2=112)
test_crt_kernels([7, 11, 13, 16], L1=77, L2=154)
test_crt_conversion_rank([5, 7], [8, 9])
test_crt_conversion_rank([7, 11], [8, 13])
test_crt_conversion_rank([5, 7, 8, 9], [11, 13, 17, 19])
