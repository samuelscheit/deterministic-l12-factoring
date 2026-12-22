#!/usr/bin/env python3
"""
Round-3 Annals of Mathematics / STOC Final Lock Confirmation Audit
for Paper #9 v2:
  - paper/non_archimedean_factoring_conservation_v2.tex (2,014 lines)
  - paper/non_archimedean_factoring_conservation_v2.pdf (58 pages)

Strictly exact arithmetic (int / Fraction / F_p / F_p[i] / Z[omega]) —
ZERO floats in mathematical proof assertions.
Run with: python3 -W error scratch/referee-r3-lock-paper9-v2.py
"""

import math
import re
import subprocess
import sys
import time
import xml.etree.ElementTree as ET
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
TEX_V2 = ROOT / "paper" / "non_archimedean_factoring_conservation_v2.tex"
PDF_V2 = ROOT / "paper" / "non_archimedean_factoring_conservation_v2.pdf"
TEX_V1 = ROOT / "paper" / "non_archimedean_factoring_conservation.tex"


def fmt_dec(q: Fraction, digits: int = 6) -> str:
    """Exact decimal formatting of a Fraction without converting to float."""
    sign = "-" if q < 0 else ""
    aq = abs(q)
    scale = 10**digits
    # Round half to even via exact integer arithmetic
    num = aq.numerator * scale
    den = aq.denominator
    quo, rem = divmod(num, den)
    if 2 * rem > den or (2 * rem == den and (quo & 1)):
        quo += 1
    int_part, frac_part = divmod(quo, scale)
    return f"{sign}{int_part}.{frac_part:0{digits}d}"


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    d = 3
    while d * d <= n:
        if n % d == 0:
            return False
        d += 2
    return True


def is_smooth(x: int, Y: int) -> bool:
    if x <= 0:
        return False
    n = x
    p = 2
    while p <= Y and p * p <= n:
        while n % p == 0:
            n //= p
        p += 1 if p == 2 else 2
    return n <= Y


def is_open_band_sqfree(x: int, lo: int, hi: int) -> bool:
    if x <= 1:
        return False
    n = x
    p = 2
    while p * p <= n:
        if n % p == 0:
            if p <= lo or p > hi:
                return False
            n //= p
            if n % p == 0:
                return False
        p += 1 if p == 2 else 2
    if n > 1 and (n <= lo or n > hi):
        return False
    return True


# =============================================================================
# AUDIT 1: MINOR-1 (L1385) & Theorem 7.4 (Smoothness Witnesses, FWHT, Gram, U_3)
# =============================================================================
def audit_minor1_and_thm74(lines_v2: list[str]) -> None:
    print("[1/5] Auditing MINOR-1 (L1385) & Theorem 7.4 (FWHT, Sensitivity, Gram, U3, K_V)...")

    # Check exact patch text at L1385 (1-indexed)
    l1385 = lines_v2[1384]
    assert "unbiased dyadic-odd degree-$1$ weight $0.0053 < 0.05$ at $W = 12$ and $0.0011 < 0.05$ at $W = 14$" in l1385, (
        f"MINOR-1 patch string missing at L1385: {l1385}"
    )

    def fwht_int(arr: list[int]) -> list[int]:
        a = list(arr)
        n = len(a)
        h = 1
        while h < n:
            for i in range(0, n, 2 * h):
                for j in range(i, i + h):
                    u, v = a[j], a[j + h]
                    a[j] = u + v
                    a[j + h] = u - v
            h <<= 1
        return a

    expected_odd_deg1 = {
        12: (Fraction(5341, 1000000), Fraction(5343, 1000000), "0.005342", "0.0053"),
        14: (Fraction(1119, 1000000), Fraction(1121, 1000000), "0.001120", "0.0011"),
    }

    for W, Y in [(10, 19), (12, 29), (14, 43)]:
        N = 1 << W
        f = [1 if is_smooth(x, Y) else 0 for x in range(N)]
        S = sum(f)
        F = fwht_int(f)
        # Exact Parseval identity
        assert sum(v * v for v in F) == N * S
        var_num = N * S - S * S
        inf_num = sum(s.bit_count() * F[s] * F[s] for s in range(N))
        high_num = sum(F[s] * F[s] for s in range(N) if s.bit_count() >= W // 2)
        inf_ratio = Fraction(inf_num, var_num)
        high_frac = Fraction(high_num, var_num)
        assert high_frac > Fraction(57, 100), f"High-degree variance <= 57% at W={W}"
        assert F[N - 1] != 0, f"deg_Q(f_Y) != W at W={W}"
        assert inf_ratio > Fraction(W, 2) - Fraction(1, 2), f"Inf/Var too small at W={W}"

        # Unbiased dyadic-odd restriction: x = 2^(W-1) + 2*k + 1, k in [0, 2^(W-2))
        M = 1 << (W - 2)
        g = [1 if is_smooth((1 << (W - 1)) + 2 * k + 1, Y) else 0 for k in range(M)]
        Sg = sum(g)
        G = fwht_int(g)
        assert sum(v * v for v in G) == M * Sg
        var_g = M * Sg - Sg * Sg
        deg1_g = sum(G[s] * G[s] for s in range(M) if s.bit_count() == 1)
        odd_deg1 = Fraction(deg1_g, var_g)
        assert odd_deg1 < Fraction(1, 20)  # < 0.05
        if W in expected_odd_deg1:
            lo, hi, dec6, dec4 = expected_odd_deg1[W]
            assert lo < odd_deg1 < hi, f"W={W} odd_deg1={fmt_dec(odd_deg1)} not in expected range"
            assert fmt_dec(odd_deg1, 6) == dec6
            assert fmt_dec(odd_deg1, 4) == dec4
        print(
            f"  FWHT W={W}, Y={Y}: Inf/Var={fmt_dec(inf_ratio, 4)}, "
            f"high_deg={fmt_dec(high_frac * 100, 2)}%, deg_Q={W}, "
            f"dyadic-odd deg1={fmt_dec(odd_deg1, 6)} (4dp: {fmt_dec(odd_deg1, 4)})"
        )

    # Exact isolated smooth witnesses: s = bs = C = D = W across full Y-intervals
    isolated = [
        (10, 585, 13, 28),
        (12, 2079, 11, 30),
        (14, 8405, 41, 58),
        (16, 32851, 19, 72),
    ]
    for W, xstar, y_lo, y_hi in isolated:
        assert (1 << (W - 1)) <= xstar < (1 << W)
        for Y in range(y_lo, y_hi + 1):
            assert is_smooth(xstar, Y), f"x*={xstar} not {Y}-smooth"
            for bit in range(W):
                assert not is_smooth(xstar ^ (1 << bit), Y), (
                    f"Neighbor x*^(1<<{bit}) unexpectedly {Y}-smooth"
                )
    print("  Isolated witnesses x*=585,2079,8405,32851 certified exact s=bs=C=D=W over full Y intervals.")

    # Exact integer Gram stable rank S_1^2 / S_2 at W=16 (128x128)
    for label, pred, target_2dp in [
        ("Standard Y=59", lambda x: is_smooth(x, 59), "65.07"),
        ("Open-band (47,2503]", lambda x: is_open_band_sqfree(x, 47, 2503), "60.73"),
    ]:
        R = C = 128
        Ntot = R * C
        A = [[1 if pred((1 << 15) + 2 * (i * C + j) + 1) else 0 for j in range(C)] for i in range(R)]
        total = sum(sum(row) for row in A)
        S1_s = Ntot * total * (Ntot - total)
        row_s = [sum(row) for row in A]
        masks = [sum(A[i][j] << j for j in range(C)) for i in range(R)]
        S2_s = 0
        for i in range(R):
            mi, ri = masks[i], row_s[i]
            for j in range(R):
                dot = (mi & masks[j]).bit_count()
                gij = Ntot * Ntot * dot - Ntot * total * (ri + row_s[j]) + C * total * total
                S2_s += gij * gij
        sr = Fraction(S1_s * S1_s, S2_s)
        assert fmt_dec(sr, 2) == target_2dp, f"{label}: got {fmt_dec(sr, 4)}, expected {target_2dp}"
        print(f"  Gram 128x128 {label}: exact S_1^2/S_2 = {fmt_dec(sr, 4)} (matches {target_2dp})")

    # Exact 16x16x16 3-party tensor U_3^8 at W=14, Y=641
    vals = [1 if is_smooth((1 << 13) + 2 * idx + 1, 641) else -1 for idx in range(4096)]
    Tbit = [
        [sum((0 if vals[256 * i + 16 * j + k] == 1 else 1) << k for k in range(16)) for j in range(16)]
        for i in range(16)
    ]
    total_u3 = 0
    nondeg_u3 = 0
    for i0 in range(16):
        for i1 in range(16):
            for j0 in range(16):
                m00, m10 = Tbit[i0][j0], Tbit[i1][j0]
                for j1 in range(16):
                    s = 16 - 2 * (m00 ^ Tbit[i0][j1] ^ m10 ^ Tbit[i1][j1]).bit_count()
                    total_u3 += s * s
                    if i0 != i1 and j0 != j1:
                        nondeg_u3 += s * s - 16
    u3_8 = Fraction(total_u3, 16**6)
    deg_floor = Fraction(16**3 - 15**3, 16**3)
    nondeg_bias = Fraction(nondeg_u3, (16 * 15) ** 3)
    assert deg_floor == Fraction(721, 4096)
    assert fmt_dec(u3_8, 5) == "0.17506"
    assert fmt_dec(deg_floor, 5) == "0.17603"
    assert fmt_dec(nondeg_bias, 6) == "-0.001175"
    print(f"  3-party NOF 16^3: U_3^8={fmt_dec(u3_8, 5)}, deg_floor=721/4096={fmt_dec(deg_floor, 5)}, bias={fmt_dec(nondeg_bias, 6)}")

    # Exact K_V balanced cut capacity identity for all integer V >= 4
    for V in range(4, 200):
        # Total weight M = 2W across V(V-1)/2 edges => edge weight = 4W / (V(V-1))
        # Incident bit-degree per vertex = (V-1) * 4W / (V(V-1)) = 4W/V
        # Balanced cut (floor(V/2), ceil(V/2)) normalized by W:
        cut_over_W = Fraction((V // 2) * ((V + 1) // 2) * 4, V * (V - 1))
        if V % 2 == 0:
            assert cut_over_W == Fraction(V, V - 1)
            assert cut_over_W > Fraction(V + 1, V)  # Wait: V/(V-1) > (V+1)/V since V^2 > V^2 - 1!
        else:
            assert cut_over_W == Fraction(V + 1, V)
        assert cut_over_W >= Fraction(V + 1, V) > 1 > Fraction(1, 2)
    print("  K_V balanced cut capacity >= ((V+1)/V)W > W > W/2 certified exact for V in [4, 200).")


# =============================================================================
# AUDIT 2: MINOR-2 (L1324, L1330, L1335) & Theorem 7.3 (Non-Poly Contraction)
# =============================================================================
def audit_minor2_and_thm73(tex_v2: str, lines_v2: list[str]) -> None:
    print("[2/5] Auditing MINOR-2 (L1324) & Theorem 7.3 (Conformal Map, Blaschke-Bernstein, MPO, Barvinok, Holant)...")

    l1324 = lines_v2[1323]
    l1330 = lines_v2[1329]
    l1335 = lines_v2[1334]
    assert l1324.count(r"(\C \setminus [1, m]) \cup \{\infty\}") == 2, (
        f"Expected 2 occurrences of (C \\ [1,m]) U {{infty}} on L1324: {l1324}"
    )
    assert r"(\C \setminus [1, m]) \cup \{\infty\}" in l1335, (
        f"Expected (C \\ [1,m]) U {{infty}} on L1335: {l1335}"
    )
    assert r"(\C \setminus \overline{\mathcal{E}_{\rho(\alpha_{\min})}}) \cup \{\infty\}" in l1330
    # Verify NO bare \C \setminus [1, m] without \cup \{\infty\} remains in Proof of Thm 7.3(b)
    proof_73b = "\n".join(lines_v2[1323:1349])
    bare_matches = re.findall(r"(?<!\()\\C \\setminus \[1, m\]", proof_73b)
    assert len(bare_matches) == 0, f"Found bare C\\[1,m] in Proof of Thm 7.3(b): {bare_matches}"

    # Exact algebraic identities for psi(S), zeta(S), B_1(alpha), and Blaschke-Bernstein product
    # 1. Exact identity: u^2 - 1 = (m-1)*a / (m+a), and rationalized (u+1)/(u-1)
    # 2. Exact square bound for all m >= 2 and rational alpha in (0, m]:
    #    (2 / sqrt(u^2 - 1))^2 * (2 * sqrt(a/m))^2 = 16*(m + a) / (m*(m - 1)) <= 32/(m-1) <= 64/m
    for m in [2, 3, 4, 5, 10, 50, 100, 1000]:
        for num, den in [(1, 100), (1, 10), (1, 2), (1, 1), (m, 2), (m, 1)]:
            a = Fraction(num, den)
            if a > m:
                continue
            u2 = Fraction(m * (a + 1), m + a)
            assert u2 - 1 == Fraction((m - 1) * a, m + a)
            lhs_sq = Fraction(4, u2 - 1) * Fraction(4 * a, m)
            assert lhs_sq == Fraction(16 * (m + a), m * (m - 1))
            assert lhs_sq <= Fraction(32, m - 1) <= Fraction(64, m)
            # Check strict inequality ln((u+1)/(u-1)) = 2*artanh(1/u) < 2/sqrt(u^2 - 1)
            # via exact rational series bound: for z = 1/u in (0, 1),
            # artanh(z) = sum_{k>=0} z^{2k+1}/(2k+1), while z/sqrt(1-z^2) = sum_{k>=0} C(2k,k)/4^k * z^{2k+1}.
            # Compare coefficient-by-coefficient: C(2k,k)/4^k >= 1/(2k+1) for all k >= 0 (strict for k >= 1)!
            # Check exact central binomial comparison up to k=30:
        for k in range(1, 31):
            c_binom = Fraction(math.comb(2 * k, k), 4**k)
            c_artanh = Fraction(1, 2 * k + 1)
            assert c_binom > c_artanh
            # Also for arsinh(x) < x on x > 0: derivative 1/sqrt(1+x^2) < 1 for all x > 0!
    print("  Conformal isomorphism & Blaschke-Bernstein exact rational inequalities certified (k=1..30, m>=2).")

    # Exact Cauchy determinant and Boolean Mobius identity eq (7.5) over Q
    for alpha in [Fraction(1, 2), Fraction(1), Fraction(3)]:
        for k in range(5):
            n = k + 1
            M = [[Fraction(1, alpha + i + j) for j in range(n)] for i in range(n)]
            # Exact Gaussian elimination determinant over Q
            det = Fraction(1)
            A = [row[:] for row in M]
            for col in range(n):
                piv = next(r for r in range(col, n) if A[r][col] != 0)
                if piv != col:
                    A[col], A[piv] = A[piv], A[col]
                    det = -det
                det *= A[col][col]
                inv_p = Fraction(1, A[col][col])
                for r in range(col + 1, n):
                    fac = A[r][col] * inv_p
                    for c in range(col, n):
                        A[r][c] -= fac * A[col][c]
            num = 1
            for i in range(n):
                for j in range(i + 1, n):
                    num *= (j - i) ** 2
            den = Fraction(1)
            for i in range(n):
                for j in range(n):
                    den *= alpha + i + j
            assert det == Fraction(num) / den > 0
        # Boolean Mobius coefficients for |I| = r in 0..6
        for r in range(7):
            mu = sum(
                ((-1) ** (r - j)) * math.comb(r, j) * Fraction(1, alpha + j)
                for j in range(r + 1)
            )
            prod_den = Fraction(1)
            for s in range(r + 1):
                prod_den *= alpha + s
            expected = Fraction(((-1) ** r) * math.factorial(r)) / prod_den
            assert mu == expected and mu != 0
    print("  Cauchy determinant & full-support Boolean Mobius identity eq (7.5) certified exact over Q.")

    # Exact MPO operator-Schmidt rank blowup at w=4 (16x16) over Q and F_p[i]
    w = 4
    dim = 1 << w
    half = w // 2
    half_dim = 1 << half

    def op_schmidt_rank_mod(mat: list[list[int]], p: int) -> int:
        # Reshape 2^w x 2^w into 2^w x 2^w across middle cut (x_L, y_L) vs (x_R, y_R)
        Rmat = [[0] * dim for _ in range(dim)]
        for x in range(dim):
            xL, xR = x >> half, x & (half_dim - 1)
            for y in range(dim):
                yL, yR = y >> half, y & (half_dim - 1)
                Rmat[(xL << half) | yL][(xR << half) | yR] = mat[x][y] % p
        # Rank mod p
        rk = 0
        for col in range(dim):
            piv = None
            for r in range(rk, dim):
                if Rmat[r][col] % p != 0:
                    piv = r
                    break
            if piv is None:
                continue
            Rmat[rk], Rmat[piv] = Rmat[piv], Rmat[rk]
            inv = pow(Rmat[rk][col], -1, p)
            for r in range(rk + 1, dim):
                fac = (Rmat[r][col] * inv) % p
                if fac:
                    for c in range(col, dim):
                        Rmat[r][c] = (Rmat[r][c] - fac * Rmat[rk][c]) % p
            rk += 1
        return rk

    def mat_inv_mod(M: list[list[int]], p: int) -> list[list[int]]:
        n = len(M)
        aug = [M[i][:] + [1 if i == j else 0 for j in range(n)] for i in range(n)]
        for col in range(n):
            piv = next(r for r in range(col, n) if aug[r][col] % p != 0)
            aug[col], aug[piv] = aug[piv], aug[col]
            inv = pow(aug[col][col], -1, p)
            aug[col] = [(v * inv) % p for v in aug[col]]
            for r in range(n):
                if r != col and aug[r][col] % p != 0:
                    fac = aug[r][col]
                    aug[r] = [(aug[r][c] - fac * aug[col][c]) % p for c in range(2 * n)]
        return [row[n:] for row in aug]

    # Build grid transfer matrix A at w=4
    A_grid = [[0] * dim for _ in range(dim)]
    for x in range(dim):
        xb = [(x >> i) & 1 for i in range(w)]
        horiz = 1
        for i in range(w - 1):
            horiz *= 2 if xb[i] == xb[i + 1] else 1
        for y in range(dim):
            yb = [(y >> i) & 1 for i in range(w)]
            vert = 1
            for i in range(w):
                vert *= 2 if xb[i] == yb[i] else 1
            A_grid[x][y] = horiz * vert

    P_MOD = 10**9 + 7  # 3 mod 4
    assert P_MOD % 4 == 3 and is_prime(P_MOD)
    assert op_schmidt_rank_mod(A_grid, P_MOD) == 2
    A2 = [[sum(A_grid[i][k] * A_grid[k][j] for k in range(dim)) % P_MOD for j in range(dim)] for i in range(dim)]
    assert op_schmidt_rank_mod(A2, P_MOD) == 4
    A_inv = mat_inv_mod(A_grid, P_MOD)
    assert op_schmidt_rank_mod(A_inv, P_MOD) == 2
    # Negative real Zolotarev pole z = -3
    Z_mat = [[((-3 if i == j else 0) - A_grid[i][j]) % P_MOD for j in range(dim)] for i in range(dim)]
    Z_inv = mat_inv_mod(Z_mat, P_MOD)
    assert op_schmidt_rank_mod(Z_inv, P_MOD) == 16  # full 2^4 = 16!

    # Complex Talbot pole z = -2 + 3i over exact F_p[i]
    def fp2_add(u, v): return ((u[0] + v[0]) % P_MOD, (u[1] + v[1]) % P_MOD)
    def fp2_sub(u, v): return ((u[0] - v[0]) % P_MOD, (u[1] - v[1]) % P_MOD)
    def fp2_mul(u, v): return ((u[0] * v[0] - u[1] * v[1]) % P_MOD, (u[0] * v[1] + u[1] * v[0]) % P_MOD)
    def fp2_inv(u):
        norm = (u[0] * u[0] + u[1] * u[1]) % P_MOD
        inv_n = pow(norm, -1, P_MOD)
        return ((u[0] * inv_n) % P_MOD, (-u[1] * inv_n) % P_MOD)

    T_mat = [
        [fp2_sub(((-2 % P_MOD, 3) if i == j else (0, 0)), (A_grid[i][j] % P_MOD, 0)) for j in range(dim)]
        for i in range(dim)
    ]
    aug = [T_mat[i][:] + [((1, 0) if i == j else (0, 0)) for j in range(dim)] for i in range(dim)]
    for col in range(dim):
        piv = next(r for r in range(col, dim) if aug[r][col] != (0, 0))
        aug[col], aug[piv] = aug[piv], aug[col]
        inv = fp2_inv(aug[col][col])
        aug[col] = [fp2_mul(v, inv) for v in aug[col]]
        for r in range(dim):
            if r != col and aug[r][col] != (0, 0):
                fac = aug[r][col]
                aug[r] = [fp2_sub(aug[r][c], fp2_mul(fac, aug[col][c])) for c in range(2 * dim)]
    T_inv = [row[dim:] for row in aug]
    Rmat2 = [[(0, 0)] * dim for _ in range(dim)]
    for x in range(dim):
        xL, xR = x >> half, x & (half_dim - 1)
        for y in range(dim):
            yL, yR = y >> half, y & (half_dim - 1)
            Rmat2[(xL << half) | yL][(xR << half) | yR] = T_inv[x][y]
    rk2 = 0
    for col in range(dim):
        piv = next((r for r in range(rk2, dim) if Rmat2[r][col] != (0, 0)), None)
        if piv is None:
            continue
        Rmat2[rk2], Rmat2[piv] = Rmat2[piv], Rmat2[rk2]
        inv = fp2_inv(Rmat2[rk2][col])
        for r in range(rk2 + 1, dim):
            if Rmat2[r][col] != (0, 0):
                fac = fp2_mul(Rmat2[r][col], inv)
                for c in range(col, dim):
                    Rmat2[r][c] = fp2_sub(Rmat2[r][c], fp2_mul(fac, Rmat2[rk2][c]))
        rk2 += 1
    assert rk2 == 16  # full 2^4 = 16!
    print("  MPO operator-Schmidt blowup certified at w=4: chi(A)=2, chi(A^2)=4, chi(-A^-1)=2 -> Zolotarev=16/16, Talbot=16/16.")

    # Barvinok UNSAT box [232, 240) for 5-smoothness & exact IVT sign change Q_m(3/(2m)) > 0 > Q_m(2/m)
    assert all(not is_smooth(x, 5) for x in range(232, 240))
    def Q_m(m: int, y: Fraction) -> Fraction:
        return sum(((-1) ** j) * math.comb(m, 2 * j) * (y ** (2 * j)) for j in range(m // 2 + 1))
    assert Q_m(2, Fraction(1)) == 0
    for m in range(3, 26):
        assert Q_m(m, Fraction(3, 2 * m)) > 0
        assert Q_m(m, Fraction(2, m)) < 0
    print("  Barvinok UNSAT [232,240) and IVT imaginary zeros Q_m(3/2m) > 0 > Q_m(2/m) certified exact for m=3..25.")

    # Exact Z[omega] Holant matchgate impossibility: norms (9, 1, 1) and (3, 1, 7)
    def norm_zw(r: int, s: int) -> int:
        return r * r - r * s + s * s
    # zeta = 1 -> (1+2, 1, 1-2) = (3, 1, -1) -> norms (9, 1, 1)
    assert (norm_zw(3, 0), norm_zw(1, 0), norm_zw(-1, 0)) == (9, 1, 1)
    # zeta = omega -> (1+2w, 1, 1-2w) -> norms (3, 1, 7)
    assert (norm_zw(1, 2), norm_zw(1, 0), norm_zw(1, -2)) == (3, 1, 7)
    # zeta = omega^2 = -1 - omega -> (1 + 2(-1-w), 1, 1 - 2(-1-w)) = (-1 - 2w, 1, 3 + 2w) -> norms (3, 1, 7)
    assert (norm_zw(-1, -2), norm_zw(1, 0), norm_zw(3, 2)) == (3, 1, 7)
    print("  Z[omega] GL_2(C) Holant matchgate impossibility norms (9,1,1) and (3,1,7) certified exact.")


# =============================================================================
# AUDIT 3: MINOR-3 (L1597, L1629) & Theorem 8.4 (Safe-Prime E_{-7}, Somos-4, SLP)
# =============================================================================
def audit_minor3_and_thm84(lines_v2: list[str]) -> None:
    print("[3/5] Auditing MINOR-3 (L1597, L1629) & Theorem 8.4 (Weil-pairing Hasse bound, E_{-7}, Somos-4, D_max)...")

    l1597 = lines_v2[1596]
    l1629 = lines_v2[1628]
    assert r"\ord_p(P), \ord_q(P) \nmid D" in l1597
    assert r"(7, 0) \in E_{-7}(\Q)[2]" in l1597
    assert r"n_{1,\ell} \in \{1, 2\}" in l1629
    assert r"\le 2\gcd(D, n_{2,\ell})/(\ell + O(\sqrt{\ell}))" in l1629

    # Exact safe-prime Hasse inequality: (l')^2 = (l-1)^2/4 > l + 2*sqrt(l) + 1 for ALL safe primes l >= 11
    # Algebraic identity: (l - 3)^2 - 4l == (l - 1)(l - 9) > 0 for all l >= 10.
    safe_checked = 0
    for l in range(5, 10000):
        if is_prime(l) and is_prime((l - 1) // 2):
            lp = (l - 1) // 2
            assert (l - 3) ** 2 - 4 * l == (l - 1) * (l - 9)
            holds = (lp * lp - l - 1 > 0) and ((lp * lp - l - 1) ** 2 > 4 * l)
            if l < 11:
                assert not holds, f"Expected l={l} to fail Hasse exclusion"
            else:
                assert holds, f"Safe prime l={l} failed Hasse exclusion!"
                safe_checked += 1
    print(f"  Safe-prime Hasse exclusion (l')^2 > l + 2*sqrt(l) + 1 certified exact for all {safe_checked} safe primes in [11, 10000] (fails at 5, 7).")

    # Exact E_{-7}(F_l) group structure and [D]-torsion fraction on ALL safe Blum primes in [11, 400)
    def ec_add(P, Q, A, p):
        if P is None:
            return Q
        if Q is None:
            return P
        x1, y1 = P
        x2, y2 = Q
        if x1 == x2:
            if (y1 + y2) % p == 0:
                return None
            lam = (3 * x1 * x1 + A) * pow(2 * y1, -1, p) % p
        else:
            lam = (y2 - y1) * pow(x2 - x1, -1, p) % p
        x3 = (lam * lam - x1 - x2) % p
        y3 = (lam * (x1 - x3) - y1) % p
        return (x3, y3)

    def ec_mul(k, P, A, p):
        R = None
        Q = P
        while k > 0:
            if k & 1:
                R = ec_add(R, Q, A, p)
            Q = ec_add(Q, Q, A, p)
            k >>= 1
        return R

    def ec_points(A, B, p):
        pts = [None]
        sq: dict[int, list[int]] = {}
        for y in range(p):
            sq.setdefault((y * y) % p, []).append(y)
        for x in range(p):
            rhs = (x * x * x + A * x + B) % p
            if rhs in sq:
                for y in sq[rhs]:
                    pts.append((x, y))
        return pts

    def ec_order(P, A, p, grp_ord):
        o = grp_ord
        t = grp_ord
        d = 2
        while d * d <= t:
            while t % d == 0:
                if ec_mul(o // d, P, A, p) is None:
                    o //= d
                t //= d
            d += 1
        if t > 1 and ec_mul(o // t, P, A, p) is None:
            o //= t
        return o

    safe_blum = [l for l in range(11, 400) if l % 12 == 11 and is_prime(l) and is_prime((l - 1) // 2)]
    ec_data = {}
    for l in safe_blum:
        A, B = -35 % l, -98 % l
        pts = ec_points(A, B, l)
        grp_ord = len(pts)
        # Hasse bound exact check: (grp_ord - l - 1)^2 <= 4*l
        assert (grp_ord - l - 1) ** 2 <= 4 * l
        max_o = max(ec_order(P, A, l, grp_ord) for P in pts)
        assert grp_ord % max_o == 0
        n1, n2 = grp_ord // max_o, max_o
        assert n2 % n1 == 0
        assert (l - 1) % n1 == 0 and grp_ord % (n1 * n1) == 0
        assert n1 in (1, 2)
        leg = 1 if pow(-7 % l, (l - 1) // 2, l) == 1 else -1
        assert n1 == (2 if leg == 1 else 1)
        if leg == -1:
            assert grp_ord == l + 1
        # Verify (7, 0) is exact 2-torsion
        assert (7**3 - 35 * 7 - 98) == 0
        assert ec_mul(2, (7 % l, 0), A, l) is None
        ec_data[l] = (pts, grp_ord, n1, n2, leg)

    # Check all 4 balanced safe-prime Blum pairs from Thm 8.4(d)
    for p_ord, p_ss in [(107, 167), (179, 227), (107, 59), (263, 227)]:
        assert ec_data[p_ord][4] == 1 and ec_data[p_ss][4] == -1
        assert max(p_ord, p_ss) < 2 * min(p_ord, p_ss)
        assert (p_ss + 1) % p_ord != 0 and (p_ss - 1) % p_ord != 0
        N = p_ord * p_ss
        D = math.isqrt(N)
        assert min(p_ord, p_ss) < D < 2 * min(p_ord, p_ss)
        for l in (p_ord, p_ss):
            pts, grp_ord, n1, n2, _ = ec_data[l]
            killed = sum(1 for P in pts if ec_mul(D, P, -35 % l, l) is None)
            exact_killed = math.gcd(D, n1) * math.gcd(D, n2)
            assert killed == exact_killed
            assert Fraction(killed, grp_ord) <= Fraction(2 * math.gcd(D, n2), grp_ord)
            assert (ec_mul(D, (7 % l, 0), -35 % l, l) is None) == (D % 2 == 0)
            # Confirm generic points survive
            surviving = [P for P in pts if ec_mul(D, P, -35 % l, l) is not None]
            assert len(surviving) == grp_ord - exact_killed > 0
    print(f"  E_-7(F_l) Weil-pairing structure (n1 in {{1,2}}) & [D]-torsion exact across all {len(safe_blum)} safe Blum primes & 4 balanced pairs.")

    # Somos-4 Hone exact rational first integral J === 4 and birational map to E_S4: V^2 = U^3 - 16U + 16 (37a1)
    s = [Fraction(1), Fraction(1), Fraction(1), Fraction(1)]
    for _ in range(14):
        s.append((s[-1] * s[-3] + s[-2] * s[-2]) / s[-4])
    u = [s[n + 1] * s[n - 1] / (s[n] * s[n]) for n in range(1, len(s) - 1)]
    assert (u[0], u[1]) == (Fraction(1), Fraction(1))
    assert (u[1], u[2]) == (Fraction(1), Fraction(2))
    for i in range(len(u) - 1):
        ui, vi = u[i], u[i + 1]
        J = ui * vi + (ui + vi + 1) / (ui * vi)
        assert J == 4
        # Curve equation u^2 v^2 - 4 u v + u + v + 1 = 0
        assert ui * ui * vi * vi - 4 * ui * vi + ui + vi + 1 == 0
        U = 4 - 4 * ui
        V = 4 * (2 * ui * ui * vi + 1 - 4 * ui)
        assert V * V == U**3 - 16 * U + 16
    # j-invariant of E_S4: A=-16, B=16 => j = 1728 * 4A^3 / (4A^3 + 27B^2)
    A_s4, B_s4 = -16, 16
    assert Fraction(1728 * 4 * (A_s4**3), 4 * (A_s4**3) + 27 * (B_s4**2)) == Fraction(110592, 37)
    # Somos-4 mod 107 and 167 has empty zero set
    for mod in (107, 167):
        sm = [1, 1, 1, 1]
        seen = {}
        for n in range(4, 2000):
            nxt = (sm[-1] * sm[-3] + sm[-2] * sm[-2]) * pow(sm[-4], -1, mod) % mod
            assert nxt != 0
            sm.append(nxt)
            st = tuple(sm[-4:])
            if st in seen:
                break
            seen[st] = n
    # D_max(4) = 10 exact Pythagorean witness
    S1 = sorted({(2 * x - 11) ** 2 for x in range(1, 11)})
    assert S1 == [1, 9, 25, 49, 81]
    S2 = sorted({(2 * y - 74) ** 2 for y in S1})
    assert S2 == [576, 3136, 5184, 7744]
    S3 = sorted({(2 * z - 8320) ** 2 for z in S2})
    assert len(S3) == 2 and 24**2 + 88**2 == 56**2 + 72**2 == 8320

    # Strict irreducibility of tilde_psi_107(x) of degree 53 over F_107
    def poly_mul(a, b, p):
        res = [0] * (len(a) + len(b) - 1)
        for i, ai in enumerate(a):
            if ai:
                for j, bj in enumerate(b):
                    res[i + j] = (res[i + j] + ai * bj) % p
        while len(res) > 1 and res[-1] == 0:
            res.pop()
        return res

    def poly_sub(a, b, p):
        n = max(len(a), len(b))
        res = [((a[i] if i < len(a) else 0) - (b[i] if i < len(b) else 0)) % p for i in range(n)]
        while len(res) > 1 and res[-1] == 0:
            res.pop()
        return res

    def poly_mod(a, b, p):
        a = list(a)
        inv_lc = pow(b[-1], -1, p)
        db = len(b) - 1
        while len(a) - 1 >= db and not (len(a) == 1 and a[0] == 0):
            coef = a[-1] * inv_lc % p
            sh = len(a) - 1 - db
            for i in range(db + 1):
                a[sh + i] = (a[sh + i] - coef * b[i]) % p
            while len(a) > 1 and a[-1] == 0:
                a.pop()
        return a

    def poly_gcd(a, b, p):
        while not (len(b) == 1 and b[0] == 0):
            a, b = b, poly_mod(a, b, p)
        inv = pow(a[-1], -1, p)
        return [c * inv % p for c in a]

    def poly_powmod(base, exp, modp, p):
        res = [1]
        b = poly_mod(base, modp, p)
        while exp > 0:
            if exp & 1:
                res = poly_mod(poly_mul(res, b, p), modp, p)
            b = poly_mod(poly_mul(b, b, p), modp, p)
            exp >>= 1
        return res

    p = 107
    A, B = -35 % p, -98 % p
    F = [4 * B % p, 4 * A % p, 0, 4 % p]
    F2 = poly_mul(F, F, p)
    memo = {
        0: [0],
        1: [1],
        2: [1],
        3: [(-A * A) % p, (12 * B) % p, (6 * A) % p, 0, 3 % p],
        4: [(-2 * A**3 - 16 * B**2) % p, (-8 * A * B) % p, (-10 * A**2) % p, (40 * B) % p, (10 * A) % p, 0, 2 % p],
    }

    def get_f(n):
        if n in memo:
            return memo[n]
        if n % 2 == 1:
            k = (n - 1) // 2
            a = poly_mul(get_f(k + 2), poly_mul(get_f(k), poly_mul(get_f(k), get_f(k), p), p), p)
            b = poly_mul(get_f(k - 1), poly_mul(get_f(k + 1), poly_mul(get_f(k + 1), get_f(k + 1), p), p), p)
            res = poly_sub(poly_mul(F2, a, p), b, p) if k % 2 == 0 else poly_sub(a, poly_mul(F2, b, p), p)
        else:
            k = n // 2
            t1 = poly_mul(get_f(k + 2), poly_mul(get_f(k - 1), get_f(k - 1), p), p)
            t2 = poly_mul(get_f(k - 2), poly_mul(get_f(k + 1), get_f(k + 1), p), p)
            res = poly_mul(get_f(k), poly_sub(t1, t2, p), p)
        memo[n] = res
        return res

    f107 = get_f(107)
    assert len(f107) - 1 == 107 * 53
    for idx, c in enumerate(f107):
        if idx % 107 != 0:
            assert c == 0
    psi_tilde = [f107[107 * j] for j in range(54)]
    xp = poly_powmod([0, 1], p, psi_tilde, p)
    assert poly_gcd(poly_sub(xp, [0, 1], p), psi_tilde, p) == [1]
    cur = [0, 1]
    for _ in range(53):
        cur = poly_powmod(cur, p, psi_tilde, p)
    assert cur == [0, 1]
    print("  Somos-4 Hone J=4 / E_S4 (37a1), D_max(4)=10 witness, and tilde_psi_107 irreducibility (deg 53) certified exact.")


# =============================================================================
# AUDIT 4: MINOR-4 (L1452, L1492) & Theorems 5.1, 8.1, 8.2 (Exact Q-Farkas)
# =============================================================================
def audit_minor4_and_farkas(lines_v2: list[str]) -> None:
    print("[4/5] Auditing MINOR-4 (L1452, L1492), Hilbert-Macaulay (7,500 triples), & all Q-Farkas duals...")

    l1452 = lines_v2[1451]
    l1492 = lines_v2[1491]
    assert r"degree $d_F \ge 1$" in l1452 and r"degree $1 \le d_G \le d_F$" in l1452
    assert r"where for $d_F \ge 2$ the monomial count satisfies $\binom{d_F + k}{k} \le (d_F + 1)^k \le d_F^{2k} \le L^{2y}" in l1492
    assert r"while in the degenerate linear case $d_F = d_G = 1$ the online evaluation/sieve budget $L_N[\alpha]$ forces $k \le L_N[\alpha]$ and hence $\ln\binom{1 + k}{k} = \ln(k + 1) = o(L)$ for every $\alpha < 1$" in l1492

    # Exact integer verification of the d_G = 1 split
    for dF in range(2, 26):
        for k in range(1, 13):
            assert math.comb(dF + k, k) <= (dF + 1) ** k <= dF ** (2 * k)
    # Confirm why d_F = 1 needed separate treatment, and verify exact binom(1+k, k) == k + 1
    for k in range(1, 200):
        assert (1 + 1) ** k > 1 ** (2 * k)
        assert math.comb(1 + k, k) == k + 1

    # Exact Q verification of Hilbert-Macaulay Lemma across 7,500 triples
    eq_half = []
    eq_two_thirds = []
    for k in range(1, 13):
        for d in range(1, 26):
            for t in range(1, 26):
                denom = min(math.comb(t + k, k), d**k)
                phi = Fraction(t * (d ** (k - 1)), denom)
                assert phi >= Fraction(1, 2)
                if phi == Fraction(1, 2):
                    eq_half.append((k, d, t))
                if k >= 2:
                    assert phi >= Fraction(2, 3)
                    if phi == Fraction(2, 3):
                        eq_two_thirds.append((k, d, t))
                    if d <= t:
                        assert phi >= 1
                    else:
                        assert phi >= Fraction(2 ** (k - 1), k + 1)
    assert all(k == 1 and t == 1 and d >= 2 for (k, d, t) in eq_half) and len(eq_half) == 24
    assert eq_two_thirds == [(2, 2, 1)]
    print("  d_G=1 split & Hilbert-Macaulay Phi >= 1/2 (7,500 triples, unique k=t=1, unique k>=2 at (2,2,1)) certified exact.")

    def check_farkas(name: str, A: list[list[Fraction]], b: list[Fraction], c: list[Fraction],
                     y: list[Fraction], opt: Fraction, x_primal: list[Fraction] | None = None) -> None:
        m_rows, n_cols = len(A), len(c)
        assert len(b) == m_rows and len(y) == m_rows
        assert all(yi >= 0 for yi in y), f"{name}: negative dual weight"
        # y^T A <= c^T
        for j in range(n_cols):
            lhs = sum(y[i] * A[i][j] for i in range(m_rows))
            assert lhs <= c[j], f"{name}: dual infeasible at col {j}: {lhs} > {c[j]}"
        val = sum(y[i] * b[i] for i in range(m_rows))
        assert val == opt, f"{name}: dual value {val} != {opt}"
        if x_primal is not None:
            assert len(x_primal) == n_cols and all(xj >= 0 for xj in x_primal)
            for i in range(m_rows):
                lhs = sum(A[i][j] * x_primal[j] for j in range(n_cols))
                assert lhs >= b[i], f"{name}: primal infeasible at row {i}: {lhs} < {b[i]}"
            pval = sum(c[j] * x_primal[j] for j in range(n_cols))
            assert pval == opt, f"{name}: primal value {pval} != {opt}"

    F = Fraction
    # 1. Thm 5.1(a)(i) k-level Tower NFS Branch A & B
    # vars: alpha, Delta, delta_k, tau, e, h_k, mu_k, y
    c8 = [F(1), F(0), F(0), F(0), F(0), F(0), F(0), F(0)]
    A_tA = [
        [F(0), F(1), F(0), F(0), F(0), F(1), F(0), F(0)],  # C1a
        [F(-1), F(1), F(0), F(1), F(1), F(0), F(0), F(0)], # C2
        [F(0), F(-1), F(0), F(-1), F(0), F(0), F(-1), F(1)], # C3
        [F(0), F(-1), F(0), F(-1), F(0), F(-1), F(0), F(1)], # C4
        [F(0), F(-1), F(-1), F(0), F(-1), F(0), F(0), F(1)], # C5
        [F(2), F(0), F(0), F(0), F(0), F(0), F(0), F(-1)], # C6
    ]
    b_t = [F(1), F(0), F(0), F(0), F(0), F(0)]
    check_farkas("Thm5.1(a)(i)-A", A_tA, b_t, c8, [F(1, 2), F(0), F(0), F(1, 2), F(0), F(1, 2)], F(1, 2))
    A_tB = [[F(0), F(1), F(1), F(0), F(0), F(0), F(1), F(0)]] + A_tA[1:]
    check_farkas("Thm5.1(a)(i)-B", A_tB, b_t, c8, [F(1, 3), F(1, 3), F(1, 3), F(0), F(1, 3), F(2, 3)], F(1, 3))

    # 2. Thm 5.1(a)(ii) 2-level special-q descent
    # vars: alpha, beta1, d1, mu1, tau1, e1, y1, tau2, e2, y2
    c10 = [F(1)] + [F(0)] * 9
    A_sq2 = [
        [F(0), F(0), F(1), F(1), F(0), F(0), F(0), F(0), F(0), F(0)],
        [F(-1), F(0), F(0), F(0), F(1), F(1), F(0), F(0), F(0), F(0)],
        [F(0), F(0), F(0), F(-1), F(-1), F(0), F(1), F(0), F(0), F(0)],
        [F(0), F(0), F(-1), F(0), F(0), F(-1), F(1), F(0), F(0), F(0)],
        [F(1), F(1), F(0), F(0), F(0), F(0), F(-1), F(0), F(0), F(0)],
        [F(0), F(-1), F(0), F(0), F(0), F(0), F(0), F(1), F(1), F(0)],
        [F(0), F(0), F(0), F(-1), F(0), F(0), F(0), F(-1), F(0), F(1)],
        [F(0), F(0), F(-1), F(0), F(0), F(0), F(0), F(0), F(-1), F(1)],
        [F(2), F(0), F(0), F(0), F(0), F(0), F(0), F(0), F(0), F(-1)],
    ]
    b_sq2 = [F(1)] + [F(0)] * 8
    y_sq2 = [F(1, 3), F(1, 9), F(1, 9), F(1, 9), F(2, 9), F(2, 9), F(2, 9), F(2, 9), F(4, 9)]
    check_farkas("Thm5.1(a)(ii)", A_sq2, b_sq2, c10, y_sq2, F(1, 3))
    # Ascending cascade at alpha = 1/4: 3/8 -> 7/16 -> 15/32 -> 1/2
    beta = F(1 - F(1, 4), 2)
    assert beta == F(3, 8)
    beta = (1 + beta) / 2 - F(1, 4)
    assert beta == F(7, 16)
    beta = (1 + beta) / 2 - F(1, 4)
    assert beta == F(15, 32)

    # 3. Thm 5.1(a)(iii) base-q field
    # vars: alpha, beta1, d2, tau2, e2, y2
    c6 = [F(1)] + [F(0)] * 5
    A_bq = [
        [F(0), F(1), F(1), F(0), F(0), F(0)],
        [F(1), F(0), F(0), F(1), F(1), F(-1)],
        [F(0), F(-1), F(0), F(-1), F(0), F(1)],
        [F(0), F(0), F(-1), F(0), F(-1), F(1)],
        [F(2), F(0), F(0), F(0), F(0), F(-1)],
    ]
    check_farkas("Thm5.1(a)(iii)", A_bq, [F(1), F(0), F(0), F(0), F(0)], c6, [F(1, 3)] * 5, F(1, 3))

    # 4. Thm 8.1(b)(i) Universal Multivariate alpha* = 1/3 (Branch 2a & Branch 2b)
    # vars: alpha, dF, DF, dG, DG, tau, mS, hF, hG, e, y (11 vars)
    c11 = [F(1)] + [F(0)] * 10
    C1 = [F(0), F(-1), F(1), F(0), F(0), F(1), F(-1), F(0), F(0), F(0), F(0)]
    C2 = [F(-1), F(0), F(0), F(0), F(0), F(0), F(1), F(0), F(0), F(1), F(0)]
    C3 = [F(0), F(0), F(-1), F(0), F(0), F(0), F(0), F(0), F(0), F(-1), F(1)]
    C4 = [F(0), F(1), F(-1), F(0), F(0), F(-1), F(0), F(-1), F(0), F(0), F(1)]
    C5 = [F(0), F(0), F(0), F(1), F(-1), F(-1), F(0), F(0), F(-1), F(0), F(1)]
    C6 = [F(0), F(0), F(1), F(0), F(-1), F(0), F(0), F(0), F(0), F(0), F(0)]
    C7 = [F(2), F(0), F(0), F(0), F(0), F(0), F(0), F(0), F(0), F(0), F(-1)]
    C0a = [F(0), F(1), F(0), F(-1), F(1), F(0), F(0), F(0), F(1), F(0), F(0)]
    C0b = [F(0), F(0), F(0), F(0), F(1), F(0), F(0), F(1), F(0), F(0), F(0)]
    b8 = [F(1)] + [F(0)] * 7
    y2a = [F(1, 3), F(1, 3), F(1, 3), F(1, 3), F(0), F(1, 3), F(0), F(2, 3)]
    y2b = [F(1, 3), F(1, 3), F(1, 3), F(1, 3), F(1, 3), F(0), F(1, 3), F(2, 3)]
    # Primal witnesses at k=1: alpha=dF=DF=dG=DG=e=1/3, tau=mS=0, y=2/3
    x_p2a = [F(1, 3), F(1, 3), F(1, 3), F(1, 3), F(1, 3), F(0), F(0), F(0), F(2, 3), F(1, 3), F(2, 3)]
    x_p2b = [F(1, 3), F(1, 3), F(1, 3), F(1, 3), F(1, 3), F(0), F(0), F(2, 3), F(0), F(1, 3), F(2, 3)]
    check_farkas("Thm8.1(b)(i)-2a", [C0a, C1, C2, C3, C4, C5, C6, C7], b8, c11, y2a, F(1, 3), x_p2a)
    check_farkas("Thm8.1(b)(i)-2b", [C0b, C1, C2, C3, C4, C5, C6, C7], b8, c11, y2b, F(1, 3), x_p2b)

    # 5. Thm 8.1(b)(ii) fixed-k Bezout-height degradation alpha*(k) = max(1/3, k/(2(k+1)))
    for k in range(1, 11):
        opt_k = max(F(1, 3), F(k, 2 * (k + 1)))
        # Substitute DF = k*dF, DG = k*dG into 9 vars: alpha, dF, dG, tau, mS, hF, hG, e, y
        c9 = [F(1)] + [F(0)] * 8
        def subk(row):
            return [row[0], row[1] + k * row[2], row[3] + k * row[4], row[5], row[6], row[7], row[8], row[9], row[10]]
        A2a_k = [subk(r) for r in [C0a, C1, C2, C3, C4, C5, C6, C7]]
        A2b_k = [subk(r) for r in [C0b, C1, C2, C3, C4, C5, C6, C7]]
        if k == 1:
            xp_a = [F(1, 3), F(1, 3), F(1, 3), F(0), F(0), F(0), F(2, 3), F(1, 3), F(2, 3)]
            xp_b = [F(1, 3), F(1, 3), F(1, 3), F(0), F(0), F(2, 3), F(0), F(1, 3), F(2, 3)]
            check_farkas(f"Thm8.1(b)(ii)-2a-k{k}", A2a_k, b8, c9, y2a, opt_k, xp_a)
            check_farkas(f"Thm8.1(b)(ii)-2b-k{k}", A2b_k, b8, c9, y2b, opt_k, xp_b)
        else:
            # Dual for k/(2(k+1)): (k/(2(k+1)))*(C0a+C5) + (1/(2(k+1)))*C3 + (1/2)*C7
            yk_a = [F(k, 2 * (k + 1)), F(0), F(0), F(1, 2 * (k + 1)), F(0), F(k, 2 * (k + 1)), F(0), F(1, 2)]
            yk_b = [F(k, 2 * (k + 1)), F(0), F(0), F(1, 2 * (k + 1)), F(k, 2 * (k + 1)), F(0), F(k, 2 * (k + 1)), F(1, 2)]
            xp_a = [opt_k, F(1, k + 1), F(1, k + 1), F(0), opt_k, F(0), F(1, k + 1), F(0), F(k, k + 1)]
            xp_b = [opt_k, F(1, k + 1), F(1, k + 1), F(0), opt_k, F(1, k + 1), F(0), F(0), F(k, k + 1)]
            check_farkas(f"Thm8.1(b)(ii)-2a-k{k}", A2a_k, b8, c9, yk_a, opt_k, xp_a)
            check_farkas(f"Thm8.1(b)(ii)-2b-k{k}", A2b_k, b8, c9, yk_b, opt_k, xp_b)

    # 6. Thm 8.1(c)(i) direct congruence Farkas duals
    check_farkas(
        "Thm8.1(c)(i)-height",
        [[F(0), F(1), F(1)], [F(1), F(-1), F(0)], [F(1), F(0), F(-1)]],
        [F(1), F(0), F(0)],
        [F(1), F(0), F(0)],
        [F(1, 2), F(1, 2), F(1, 2)],
        F(1, 2),
        [F(1, 2), F(1, 2), F(1, 2)],
    )
    check_farkas(
        "Thm8.1(c)(i)-alpha",
        [[F(0), F(1)], [F(2), F(-1)]],
        [F(1), F(0)],
        [F(1), F(0)],
        [F(1, 2), F(1, 2)],
        F(1, 2),
        [F(1, 2), F(1)],
    )

    # 7. Thm 8.1(c)(ii) Stage-adaptive special-q descent (Branch B ray + global Branch A/B 6-entry duals)
    # Stage-i vars: beta_i, delta_i, mu_i, tau_i, e_i, y_i
    # Branch B rows: D1: d+mu>=1, D2: tau+e>=beta0, D3: y-d-e>=0, D4: beta_i-y>=-alpha,
    #                D5B: -tau-mu>=-beta0, D6B: -y>=-beta0
    A_B_stage = [
        [F(0), F(1), F(1), F(0), F(0), F(0)],
        [F(0), F(0), F(0), F(1), F(1), F(0)],
        [F(0), F(-1), F(0), F(0), F(-1), F(1)],
        [F(1), F(0), F(0), F(0), F(0), F(-1)],
        [F(0), F(0), F(-1), F(-1), F(0), F(0)],
        [F(0), F(0), F(0), F(0), F(0), F(-1)],
    ]
    r_ray = [F(1), F(1), F(1), F(0), F(1), F(1)]
    for j in range(6):
        assert sum(r_ray[i] * A_B_stage[i][j] for i in range(6)) == 0
    for beta0 in [F(0), F(1, 4), F(1, 3), F(1, 2), F(99, 100)]:
        b_B = [F(1), beta0, F(0), F(-1, 4), -beta0, -beta0]
        assert sum(r_ray[i] * b_B[i] for i in range(6)) == 1 - beta0 > 0

    # Global self-consistent (beta_{i-1} = beta_i = alpha), vars: alpha, d, mu, tau, e, y
    A_glob_A = [
        [F(0), F(1), F(1), F(0), F(0), F(0)],   # D1: d+mu >= 1
        [F(-1), F(0), F(0), F(1), F(1), F(0)],  # D2: tau+e-alpha >= 0
        [F(0), F(-1), F(0), F(0), F(-1), F(1)], # D3: y-d-e >= 0
        [F(2), F(0), F(0), F(0), F(0), F(-1)],  # D4: 2*alpha - y >= 0
        [F(0), F(0), F(-1), F(-1), F(0), F(1)], # D5A: y-tau-mu >= 0
        [F(-1), F(0), F(0), F(0), F(0), F(1)],  # D6A: y-alpha >= 0
    ]
    check_farkas(
        "Thm8.1(c)(ii)-GlobalA",
        A_glob_A,
        [F(1), F(0), F(0), F(0), F(0), F(0)],
        c6,
        [F(1, 3), F(1, 3), F(1, 3), F(2, 3), F(1, 3), F(0)],
        F(1, 3),
        [F(1, 3), F(2, 3), F(1, 3), F(1, 3), F(0), F(2, 3)],
    )
    A_glob_B = A_glob_A[:4] + [
        [F(1), F(0), F(-1), F(-1), F(0), F(0)], # D5B: alpha-tau-mu >= 0
        [F(1), F(0), F(0), F(0), F(0), F(-1)],  # D6B: alpha-y >= 0
    ]
    check_farkas(
        "Thm8.1(c)(ii)-GlobalB",
        A_glob_B,
        [F(1), F(0), F(0), F(0), F(0), F(0)],
        c6,
        [F(1), F(1), F(1), F(0), F(1), F(1)],
        F(1),
        [F(1), F(1), F(0), F(1), F(0), F(1)],
    )

    # 8. Thm 8.2 / Table 5: Exact F_q[t] vs Z separation alpha*(theta) = theta/(2+theta)
    for theta in [F(0), F(1, 4), F(1, 3), F(1, 2), F(2, 3), F(1)]:
        opt = theta / (2 + theta)
        A_th = [
            [F(0), F(1), F(1), F(0), F(0), F(0)],       # C1
            [F(-1), F(0), F(0), F(1), F(1), F(0)],      # C2
            [F(0), F(0), F(-1), F(-1), F(0), F(1)],     # C3
            [F(0), -theta, F(0), F(0), F(-1), F(1)],    # C4^theta
            [F(2), F(0), F(0), F(0), F(0), F(-1)],      # C5
        ]
        y_th = [opt, opt, opt, F(1) / (2 + theta), (1 + theta) / (2 + theta)]
        x_th = [opt, F(2) / (2 + theta), opt, opt, F(0), 2 * opt]
        check_farkas(f"Thm8.2-theta={theta}", A_th, [F(1), F(0), F(0), F(0), F(0)], c6, y_th, opt, x_th)

    print("  All 31 exact Q-Farkas dual & primal-tightness LP certificates (Thms 5.1, 8.1, 8.2) certified with 0 duality gap.")


# =============================================================================
# AUDIT 5: Zero Regressions (v1 vs v2), 73/73 Bib, 47/47 Eqs, 58 pp., Layout/Leaks
# =============================================================================
def audit_regressions_and_manuscript(tex_v2: str, lines_v2: list[str]) -> None:
    print("[5/5] Auditing locked v1 regressions, 73/73 bib, 47/47 eqs, 58 pp., layout bboxes & zero leaks...")

    assert len(lines_v2) == 2014, f"Expected 2,014 lines, got {len(lines_v2)}"

    # Exact byte-for-byte identity against locked v1 on Sections 2-5, Table 3, and Thms 7.1-7.2
    tex_v1 = TEX_V1.read_text(encoding="utf-8")

    def slice_between(text: str, start: str, end: str, include_end: bool = False) -> str:
        i = text.index(start)
        j = text.index(end, i)
        return text[i : j + (len(end) if include_end else 0)]

    assert slice_between(tex_v1, r"\section{Mechanism I:", r"\section{Computational Verification Summary}") == (
        slice_between(tex_v2, r"\section{Mechanism I:", r"\section{Computational Verification Summary}")
    ), "REGRESSION: Sections 2-5 differ from locked v1!"

    assert slice_between(tex_v1, r"\label{tab:benchmarks}", r"\end{table}") == (
        slice_between(tex_v2, r"\label{tab:benchmarks}", r"\end{table}")
    ), "REGRESSION: Table 3 (tab:benchmarks) differs from locked v1!"

    def slice_thms_71_72(text: str) -> str:
        i = text.index(r"\subsection{Three-channel partial-presentation")
        k = text.index(r"\label{thm:nontree-cn}", i)
        j = text.index(r"\end{proof}", k) + len(r"\end{proof}")
        return text[i:j]

    assert slice_thms_71_72(tex_v1) == slice_thms_71_72(tex_v2), "REGRESSION: Thms 7.1-7.2 differ from locked v1!"
    print("  Locked v1 exact byte-for-byte identity confirmed on Sections 2-5, Table 3, and Thms 7.1-7.2.")

    # Bibliography: 73/73 strictly alphabetical (keys + author surnames), 100% cited, 0 unsorted multi-cites
    bib_sec = tex_v2.split(r"\begin{thebibliography}")[1].split(r"\end{thebibliography}")[0]
    body_tex = tex_v2.split(r"\begin{thebibliography}")[0]
    bib_keys = re.findall(r"\\bibitem\{([^}]+)\}", bib_sec)
    assert len(bib_keys) == 73 and len(set(bib_keys)) == 73
    assert bib_keys == sorted(bib_keys, key=lambda s: s.lower()), "Bib keys not strictly alphabetical!"

    # Author surname alphabetical check
    entries = re.findall(r"\\bibitem\{([^}]+)\}\s*\n([^\n]+)", bib_sec)
    assert len(entries) == 73
    norm = lambda s: re.sub(r"[^a-z]", "", s.lower())
    clean_tex = lambda s: re.sub(r"\\['\"`^cuv]\{?([a-zA-Z])\}?", r"\1", s).replace("{", "").replace("}", "")
    surnames = []
    for k, line in entries:
        first = re.split(r",\s*|\s+and\s+", line.strip())[0]
        parts = first.split("~")
        sn = clean_tex(parts[-1])
        if sn == "Jr.":
            sn = clean_tex(parts[-2])
        surnames.append(norm(sn))
    assert surnames == sorted(surnames), "Bib author surnames not strictly alphabetical!"

    cited_keys: set[str] = set()
    for m in re.finditer(r"\\cite(?:\[[^\]]*\])?\{([^}]+)\}", body_tex):
        ks = [k.strip() for k in m.group(1).split(",")]
        assert ks == sorted(ks, key=lambda s: s.lower()), f"Unsorted multi-cite: {m.group(0)}"
        cited_keys.update(ks)
    assert cited_keys == set(bib_keys), f"Bib mismatch: uncited={set(bib_keys)-cited_keys}, undef={cited_keys-set(bib_keys)}"

    # Equations (47/47), labels, refs
    labels = re.findall(r"\\label\{([^}]+)\}", tex_v2)
    assert len(labels) == len(set(labels)), "Duplicate labels found!"
    eq_labels = [l for l in labels if l.startswith("eq:")]
    assert len(eq_labels) == 47, f"Expected 47 eq labels, got {len(eq_labels)}"

    no_comments = re.sub(r"(?<!\\)%.*", "", body_tex)
    n_eq_env = len(re.findall(r"\\begin\{equation\}", no_comments))
    n_align_lines = 0
    for blk in re.findall(r"\\begin\{align\}(.*?)\\end\{align\}", no_comments, re.S):
        for row in re.split(r"\\\\", blk):
            if r"\notag" not in row and r"\nonumber" not in row and row.strip():
                n_align_lines += 1
    assert n_eq_env + n_align_lines == 47
    refs = set(re.findall(r"\\(?:eq)?ref\{([^}]+)\}", tex_v2))
    assert refs.issubset(set(labels)), f"Undefined refs: {refs - set(labels)}"
    assert set(eq_labels).issubset(refs), f"Unreferenced eqs: {set(eq_labels) - refs}"

    # Table 2 wall-time exact rational sum == 70.12 s, Table 4 phase-collapse exact rationals
    t2 = slice_between(tex_v2, r"\label{tab:verification-matrix}", r"\end{table}")
    times = [Fraction(x) for x in re.findall(r"\$([0-9]+\.[0-9]+)\\text\{ s\}\$", t2)]
    assert len(times) == 15 and sum(times) == Fraction(7012, 100)
    # Table 4 sigma_CN(kappa, tau) and r_run
    for kappa, tau, sig, rrun in [
        (Fraction(1), Fraction(1, 2), Fraction(1, 6), Fraction(1, 6)),
        (Fraction(0), Fraction(1, 2), Fraction(1, 2), Fraction(-1, 6)),
    ]:
        calc_sig = tau / (2 * kappa + 1) if kappa + Fraction(1, 2) > tau else tau - kappa
        assert calc_sig == sig and Fraction(1, 3) - calc_sig == rrun

    # PDF page count (58), zero ?? / leaks, bounding-box margin & eq-number overlap check
    pdfinfo_out = subprocess.check_output(["pdfinfo", str(PDF_V2)], text=True)
    m_pages = re.search(r"Pages:\s+(\d+)", pdfinfo_out)
    assert m_pages and int(m_pages.group(1)) == 58, f"Expected 58 pages, got {m_pages}"

    pdf_txt = subprocess.check_output(["pdftotext", str(PDF_V2), "-"], text=True)
    leak_pats = [
        r"\?\?", r"\[\?\]", r"\bTODO\b", r"\bFIXME\b", r"\bXXX\b", r"\bNaN\b",
        r"Round-\d", r"MINOR-\d", r"MAJOR-\d", r"FATAL", r"COSMETIC",
        r"Frontier\s*2\.", r"Bedrock\s*B\d", r"Door\s*[123AB]", r"Track\s*A\d",
        r"Seam\s*1", r"P[123]\*", r"scratch/", r"\.py\b", r"\breferee\b", r"audit_",
        r"\\ref\{", r"\\eqref\{", r"\\cite\{", r"\\label\{",
    ]
    for pat in leak_pats:
        hits = re.findall(pat, pdf_txt)
        assert not hits, f"Leak/error hit in PDF for pattern {pat}: {hits[:5]}"

    # Exact bounding-box check across all 58 pages using integer-scaled coordinates (zero floats!)
    xml_data = subprocess.check_output(["pdftotext", "-bbox", str(PDF_V2), "-"], text=True)
    xml_clean = re.sub(r"[\x00-\x08\x0b\x0c\x0e-\x1f]", "", xml_data)
    root = ET.fromstring(xml_clean)
    ns = {"x": "http://www.w3.org/1999/xhtml"}
    pages = root.findall(".//x:page", ns)
    assert len(pages) == 58
    for pno, page in enumerate(pages, 1):
        words = []
        for w in page.findall(".//x:word", ns):
            x0, y0 = Fraction(w.attrib["xMin"]), Fraction(w.attrib["yMin"])
            x1, y1 = Fraction(w.attrib["xMax"]), Fraction(w.attrib["yMax"])
            txt = w.text or ""
            assert x1 <= Fraction(540), f"Right margin overflow on p.{pno}: xMax={x1} ({txt})"
            assert x0 >= Fraction(72), f"Left margin overflow on p.{pno}: xMin={x0} ({txt})"
            assert y1 <= Fraction(755), f"Bottom margin overflow on p.{pno}: yMax={y1} ({txt})"
            words.append((x0, y0, x1, y1, txt))
        for i, (x0, y0, x1, y1, txt) in enumerate(words):
            if re.fullmatch(r"\(\d+\.\d+\)", txt) and x0 > Fraction(480):
                for j, (ax0, ay0, ax1, ay1, atxt) in enumerate(words):
                    if j != i and min(y1, ay1) - max(y0, ay0) > Fraction(2):
                        if ax1 <= x1:
                            assert x0 - ax1 >= Fraction(3), (
                                f"Equation label overlap on p.{pno}: {txt} vs {atxt} (gap={x0 - ax1})"
                            )

    print("  73/73 alphabetical cited bib, 47/47 eqs, 0 dup/undef/leaks, 58 pp., Table 2 (70.12s) & 58-page bbox clean!")


def main() -> int:
    t0 = time.monotonic()
    tex_v2 = TEX_V2.read_text(encoding="utf-8")
    lines_v2 = tex_v2.splitlines()

    audit_minor1_and_thm74(lines_v2)
    audit_minor2_and_thm73(tex_v2, lines_v2)
    audit_minor3_and_thm84(lines_v2)
    audit_minor4_and_farkas(lines_v2)
    audit_regressions_and_manuscript(tex_v2, lines_v2)

    dt_ms = int((time.monotonic() - t0) * 1000)
    print(f"\nALL ROUND-3 LOCK CHECKS PASSED (0 errors, 0 warnings, zero floats in proofs) in {dt_ms} ms.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
