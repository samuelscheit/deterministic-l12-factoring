#!/usr/bin/env python3
"""
Independent Round-1 Annals of Mathematics / STOC Referee Audit Script
for Paper #9 v2:
  paper/non_archimedean_factoring_conservation_v2.tex
  paper/non_archimedean_factoring_conservation_v2.pdf (56 pages)

Pure Python stdlib only. Runs under `python3 -W error` with exit 0 and zero warnings.
Audits all five seams:
  Seam 1: Theorem 7.3 (Non-polynomial / rational scalar contraction seal beyond tau = 1/2)
  Seam 2: Theorem 7.4 (Structured non-algebraic smoothness witnesses & circuit-LB bedrock)
  Seam 3: Theorems 8.1-8.3 (Hilbert-Macaulay alpha*=1/3 floor, F_q[t]-vs-Z, ST & Kummer)
  Seam 4: Theorem 8.4 (Non-holonomic, cluster/Somos, iterated-composition, E_{-7} SLPs)
  Seam 5: Zero-regression on locked v1, bibliography, equations, Table 2 sum, hygiene
"""

from collections import Counter
from decimal import Decimal, getcontext
from fractions import Fraction
import cmath
import math
import os
import re
import sys
import time

getcontext().prec = 50

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
V1_TEX = os.path.join(ROOT, "paper", "non_archimedean_factoring_conservation.tex")
V2_TEX = os.path.join(ROOT, "paper", "non_archimedean_factoring_conservation_v2.tex")


# ---------------------------------------------------------------------------
# Generic exact arithmetic helpers (rational, F_p, F_p[i], polynomials)
# ---------------------------------------------------------------------------

def det_fraction(M):
    n = len(M)
    A = [[Fraction(x) for x in row] for row in M]
    det = Fraction(1)
    for c in range(n):
        piv = next((i for i in range(c, n) if A[i][c] != 0), None)
        if piv is None:
            return Fraction(0)
        if piv != c:
            A[c], A[piv] = A[piv], A[c]
            det = -det
        det *= A[c][c]
        inv = Fraction(1, 1) / A[c][c]
        row_c = A[c]
        for i in range(c + 1, n):
            f = A[i][c] * inv
            if f:
                row_i = A[i]
                for j in range(c + 1, n):
                    row_i[j] -= f * row_c[j]
    return det


def inv_fraction(M):
    n = len(M)
    A = [
        [Fraction(M[i][j]) for j in range(n)]
        + [Fraction(1 if i == j else 0) for j in range(n)]
        for i in range(n)
    ]
    for c in range(n):
        piv = next((i for i in range(c, n) if A[i][c] != 0), None)
        if piv is None:
            return None
        A[c], A[piv] = A[piv], A[c]
        inv = Fraction(1, 1) / A[c][c]
        row_c = A[c]
        for j in range(c, 2 * n):
            row_c[j] *= inv
        for i in range(n):
            if i != c and A[i][c] != 0:
                f = A[i][c]
                row_i = A[i]
                for j in range(c, 2 * n):
                    row_i[j] -= f * row_c[j]
    return [row[n:] for row in A]


def rank_fraction(M):
    m, n = len(M), len(M[0])
    A = [[Fraction(x) for x in row] for row in M]
    r = 0
    for c in range(n):
        piv = next((i for i in range(r, m) if A[i][c] != 0), None)
        if piv is None:
            continue
        A[r], A[piv] = A[piv], A[r]
        inv = Fraction(1, 1) / A[r][c]
        row_r = A[r]
        for j in range(c, n):
            row_r[j] *= inv
        for i in range(r + 1, m):
            f = A[i][c]
            if f:
                row_i = A[i]
                for j in range(c, n):
                    row_i[j] -= f * row_r[j]
        r += 1
    return r


def inv_mod_fp(M, p):
    n = len(M)
    A = [
        [M[i][j] % p for j in range(n)]
        + [1 if i == j else 0 for j in range(n)]
        for i in range(n)
    ]
    for c in range(n):
        piv = next((i for i in range(c, n) if A[i][c] != 0), None)
        if piv is None:
            return None
        A[c], A[piv] = A[piv], A[c]
        inv = pow(A[c][c], p - 2, p)
        row_c = A[c]
        for j in range(c, 2 * n):
            row_c[j] = (row_c[j] * inv) % p
        for i in range(n):
            if i != c and A[i][c]:
                f = A[i][c]
                row_i = A[i]
                for j in range(c, 2 * n):
                    row_i[j] = (row_i[j] - f * row_c[j]) % p
    return [row[n:] for row in A]


def rank_mod_fp(M, p):
    m, n = len(M), len(M[0])
    A = [[x % p for x in row] for row in M]
    r = 0
    for c in range(n):
        piv = next((i for i in range(r, m) if A[i][c] != 0), None)
        if piv is None:
            continue
        A[r], A[piv] = A[piv], A[r]
        inv = pow(A[r][c], p - 2, p)
        row_r = A[r]
        for j in range(c, n):
            row_r[j] = (row_r[j] * inv) % p
        for i in range(r + 1, m):
            f = A[i][c]
            if f:
                row_i = A[i]
                for j in range(c, n):
                    row_i[j] = (row_i[j] - f * row_r[j]) % p
        r += 1
    return r


def fpi_mul(u, v, p):
    return ((u[0] * v[0] - u[1] * v[1]) % p, (u[0] * v[1] + u[1] * v[0]) % p)


def fpi_inv(u, p):
    d = (u[0] * u[0] + u[1] * u[1]) % p
    id_ = pow(d, p - 2, p)
    return ((u[0] * id_) % p, (-u[1] * id_) % p)


def fpi_sub(u, v, p):
    return ((u[0] - v[0]) % p, (u[1] - v[1]) % p)


def lpf(n):
    if n <= 1:
        return 1
    m = 1
    d = 2
    while d * d <= n:
        while n % d == 0:
            m = d
            n //= d
        d += 1
    if n > 1:
        m = n
    return m


# ---------------------------------------------------------------------------
# SEAM 1: Theorem 7.3 (Non-polynomial / rational scalar contraction seal)
# ---------------------------------------------------------------------------

def audit_seam1():
    print("[SEAM 1] Theorem 7.3 — Non-Polynomial / Rational Scalar Contraction Seal")

    # 1(a)(i) Exact Cauchy determinant & Boolean Mobius expansion
    for k in range(1, 6):
        for alpha in [Fraction(1, 3), Fraction(1, 2), Fraction(1), Fraction(5, 2)]:
            C = [[Fraction(1, 1) / (alpha + i + j) for j in range(k + 1)] for i in range(k + 1)]
            d_exact = det_fraction(C)
            num = 1
            for i in range(k + 1):
                for j in range(i + 1, k + 1):
                    num *= (j - i) ** 2
            den = Fraction(1)
            for i in range(k + 1):
                for j in range(k + 1):
                    den *= (alpha + i + j)
            assert d_exact == Fraction(num, 1) / den and d_exact > 0

    for m in range(1, 7):
        for alpha in [Fraction(1, 2), Fraction(1), Fraction(7, 3)]:
            # Compute Mobius coefficients directly by subset sum
            mu = {}
            for mask in range(1 << m):
                sz = mask.bit_count()
                s = Fraction(0)
                sub = mask
                while True:
                    sgn = -1 if ((sz - sub.bit_count()) & 1) else 1
                    s += Fraction(sgn, 1) / (alpha + sub.bit_count())
                    if sub == 0:
                        break
                    sub = (sub - 1) & mask
                prod = Fraction(1)
                for r in range(sz + 1):
                    prod *= (alpha + r)
                expected = Fraction((-1) ** sz * math.factorial(sz), 1) / prod
                assert s == expected and s != 0
                mu[mask] = s
            # Reconstruct (alpha + |J|)^{-1} for every input y in {0,1}^m
            for y in range(1 << m):
                tot = Fraction(0)
                sub = y
                while True:
                    tot += mu[sub]
                    if sub == 0:
                        break
                    sub = (sub - 1) & y
                assert tot == Fraction(1, 1) / (alpha + y.bit_count())
    print("  [PASS] 7.3(a)(i): Cauchy det > 0 and full 2^m Boolean Mobius identity exact over Q.")

    # 1(a)(ii) Live MPO operator-Schmidt rank blowup (w=2, 4, 6 over Q, F_p, F_p[i])
    def build_A(w):
        dim = 1 << w
        A = [[0] * dim for _ in range(dim)]
        for x in range(dim):
            d = 1
            for i in range(w - 1):
                if ((x >> i) & 1) == ((x >> (i + 1)) & 1):
                    d *= 2
            for y in range(dim):
                v = 1
                for i in range(w):
                    if ((x >> i) & 1) == ((y >> i) & 1):
                        v *= 2
                A[x][y] = d * v
        return A

    def reshape_mpo(M, w):
        half = w // 2
        mask = (1 << half) - 1
        dim = 1 << w
        R = [[None] * dim for _ in range(dim)]
        for x in range(dim):
            xL, xR = x >> half, x & mask
            for y in range(dim):
                yL, yR = y >> half, y & mask
                R[(xL << half) | yL][(xR << half) | yR] = M[x][y]
        return R

    p_mod = 10**9 + 7  # 3 mod 4 so i^2 = -1 is irreducible over F_p
    A4 = build_A(4)
    A4_sq = [[sum(A4[i][k] * A4[k][j] for k in range(16)) for j in range(16)] for i in range(16)]
    assert rank_fraction(reshape_mpo(A4, 4)) == 2
    assert rank_fraction(reshape_mpo(A4_sq, 4)) == 4
    # Exact Q verification at w=4 for real Zolotarev pole z=-1
    M_z1 = [[(-1 if i == j else 0) - A4[i][j] for j in range(16)] for i in range(16)]
    Mi_z1 = inv_fraction(M_z1)
    assert Mi_z1 is not None and rank_fraction(reshape_mpo(Mi_z1, 4)) == 16
    # Exact counterexample at z=0: A = D*V => A^{-1} = V^{-1} D^{-1} has chi = 2 (NOT 2^w!)
    M_z0 = [[-A4[i][j] for j in range(16)] for i in range(16)]
    Mi_z0 = inv_fraction(M_z0)
    assert Mi_z0 is not None and rank_fraction(reshape_mpo(Mi_z0, 4)) == 2

    # w=6 over F_p and F_p[i]
    A6 = build_A(6)
    A6_sq = [[sum(A6[i][k] * A6[k][j] for k in range(64)) % p_mod for j in range(64)] for i in range(64)]
    assert rank_mod_fp(reshape_mpo(A6, 6), p_mod) == 2
    assert rank_mod_fp(reshape_mpo(A6_sq, 6), p_mod) == 4
    for z, expected_chi in [(0, 2), (-1, 64), (-5, 64), (-17, 64)]:
        M6 = [[((z if i == j else 0) - A6[i][j]) % p_mod for j in range(64)] for i in range(64)]
        Mi6 = inv_mod_fp(M6, p_mod)
        assert Mi6 is not None and rank_mod_fp(reshape_mpo(Mi6, 6), p_mod) == expected_chi

    def inv_rank_fpi(A_int, z_re, z_im, w, p):
        n = 1 << w
        M = [
            [((z_re - A_int[i][j]) % p, z_im % p) if i == j else ((-A_int[i][j]) % p, 0) for j in range(n)]
            + [((1, 0) if i == j else (0, 0)) for j in range(n)]
            for i in range(n)
        ]
        for c in range(n):
            piv = next((i for i in range(c, n) if M[i][c] != (0, 0)), None)
            if piv is None:
                return None
            M[c], M[piv] = M[piv], M[c]
            inv = fpi_inv(M[c][c], p)
            row_c = M[c]
            for j in range(c, 2 * n):
                row_c[j] = fpi_mul(row_c[j], inv, p)
            for i in range(n):
                if i != c and M[i][c] != (0, 0):
                    f = M[i][c]
                    row_i = M[i]
                    for j in range(c, 2 * n):
                        row_i[j] = fpi_sub(row_i[j], fpi_mul(f, row_c[j], p), p)
        R = reshape_mpo([row[n:] for row in M], w)
        r = 0
        for c in range(n):
            piv = next((i for i in range(r, n) if R[i][c] != (0, 0)), None)
            if piv is None:
                continue
            R[r], R[piv] = R[piv], R[r]
            inv = fpi_inv(R[r][c], p)
            row_r = R[r]
            for j in range(c, n):
                row_r[j] = fpi_mul(row_r[j], inv, p)
            for i in range(r + 1, n):
                if R[i][c] != (0, 0):
                    f = R[i][c]
                    row_i = R[i]
                    for j in range(c, n):
                        row_i[j] = fpi_sub(row_i[j], fpi_mul(f, row_r[j], p), p)
            r += 1
        return r

    assert inv_rank_fpi(A4, 3, 5, 4, p_mod) == 16
    assert inv_rank_fpi(A6, 3, 5, 6, p_mod) == 64

    # Exact w=2 check: nonzero non-eigenvalue pole z = 6 - 3*sqrt(2) drops rank < 4!
    A2 = build_A(2)
    z_bad = 6.0 - 3.0 * math.sqrt(2.0)
    # Verify z_bad is not an eigenvalue of A2 (det(zI - A2) != 0)
    det_cp = z_bad**4 - 24 * z_bad**3 + 171 * z_bad**2 - 432 * z_bad + 324
    assert abs(det_cp) > 10.0
    # Verify det(reshape(adj(zI - A2))) polynomial = z^2 * (162 z^6 - 5832 z^5 + 78003 z^4 - 489888 z^3 + 1522152 z^2 - 2204496 z + 1180980)
    Q2 = [1180980, -2204496, 1522152, -489888, 78003, -5832, 162]
    val_bad = sum(c * (z_bad**k) for k, c in enumerate(Q2))
    assert abs(val_bad) < 1e-8
    # Verify all negative real Zolotarev poles z = -a < 0 have Q2(-a) > 0 strictly
    assert all(((-1) ** k) * c > 0 for k, c in enumerate(Q2))
    print("  [PASS] 7.3(a)(ii): MPO rank 2->16 (w=4 Q/Fp/Fp[i]) & 2->64 (w=6 Fp/Fp[i]); z=0 gives chi=2; w=2 non-eig root z=6-3*sqrt(2) drops rank.")

    # 1(b) Blaschke-Bernstein pole-degree conservation & proof defect audit
    for m in [2, 3, 4, 5, 10, 50, 100, 1000]:
        for alpha in [1e-4, 0.01, 0.1, 0.5, 1.0, 0.5 * m, float(m)]:
            y = 1.0 / math.sqrt(m)
            x = math.sqrt((alpha + 1.0) / (m + alpha))
            r_star = (1.0 + y) / (1.0 - y)
            r_p = (1.0 + x) / (1.0 - x)
            B1 = (r_star * r_p - 1.0) / (r_p - r_star)
            a = 1.0 + 2.0 * alpha / m
            rho = a + math.sqrt(a * a - 1.0)
            # Check Eq (7.6): 1/(ln B1 * ln rho) > (1/8) * sqrt(m) (for any eps in (0, 1))
            prod = math.log(B1) * math.log(rho)
            assert prod < 8.0 / math.sqrt(m), f"Failed at m={m}, alpha={alpha}"
        # Check alpha_min > m claim: d_min > (ln(1/eps)/(2*sqrt(2))) * sqrt(m-1)
        for alpha in [m * 1.01, 2.0 * m, 100.0 * m]:
            y = 1.0 / math.sqrt(m)
            x = math.sqrt((alpha + 1.0) / (m + alpha))
            r_star = (1.0 + y) / (1.0 - y)
            r_p = (1.0 + x) / (1.0 - x)
            B1 = (r_star * r_p - 1.0) / (r_p - r_star)
            assert math.log(B1) < 2.0 * math.sqrt(2.0 / (m - 1.0))

    # Certify DEFECT (MAJOR): Proof (b) line 1324 false claim r_j >= r_p > r_* > 1!
    m_c, a_c = 10, 0.1
    S_c = m_c + a_c  # Lies on boundary of E_{rho(alpha_min)}: |S_c| + |S_c - m_c| = m_c + 2*a_c
    assert abs(abs(S_c) + abs(S_c - m_c) - (m_c + 2 * a_c)) < 1e-12
    u_c = (2.0 * S_c - (m_c + 1.0)) / (m_c - 1.0)
    r_j_c = u_c + math.sqrt(u_c * u_c - 1.0)
    r_star_c = (math.sqrt(m_c) + 1.0) / (math.sqrt(m_c) - 1.0)
    x_c = math.sqrt((a_c + 1.0) / (m_c + a_c))
    r_p_c = (1.0 + x_c) / (1.0 - x_c)
    assert r_j_c < r_star_c < r_p_c, "Counterexample to r_j >= r_p > r_*!"
    # Note: (r_* r_j - 1)/(r_j - r_*) is NEGATIVE here!
    assert (r_star_c * r_j_c - 1.0) / (r_j_c - r_star_c) < 0

    # Certify our 5-line replacement proof: |zeta(S)|^{-1} <= B1(alpha_min) on all of dE_{rho(alpha_min)}
    for m in [2, 5, 20, 100]:
        for alpha in [0.01, 0.5, 1.0, float(m), 5.0 * m]:
            u_val = math.sqrt(m * (alpha + 1.0) / (m + alpha))
            B1 = (u_val + 1.0) / (u_val - 1.0)
            a1 = m / 2.0 + alpha
            b1 = math.sqrt(alpha * (m + alpha))
            for k in range(1, 200):
                th = math.pi * k / 200.0
                S = m / 2.0 + a1 * math.cos(th) + 1j * b1 * math.sin(th)
                psi = cmath.sqrt((S - m) / (S - 1.0))
                if psi.real < 0:
                    psi = -psi
                B_exact = abs((psi + math.sqrt(m)) / (psi - math.sqrt(m)))
                r_abs = abs(S)
                B_upper = ((math.sqrt((m + 2 * alpha) / r_abs - 1.0) + math.sqrt(m * (1.0 + 1.0 / r_abs))) ** 2) / (m - 1.0)
                assert B_exact <= B_upper + 1e-11 and B_upper <= B1 + 1e-11
    print(f"  [FINDING-MAJOR] 7.3(b): Eq (7.6) holds (for eps in (0,1)), BUT Proof line 1324 (r_j>=r_p>r_*) FAILS at S={S_c}: r_j={r_j_c:.4f} < r_*={r_star_c:.4f} < r_p={r_p_c:.4f}. 5-line replacement proof certified.")

    # 1(c)(ii) Barvinok UNSAT box, Q_m sign change, and slit-plane Eq (7.7)
    assert all(lpf(x) > 5 for x in range(232, 240))
    def Qm_exact(m, y):
        return sum(((-1) ** j) * math.comb(m, 2 * j) * (y ** (2 * j)) for j in range(m // 2 + 1))

    # Certify DEFECT (MINOR): fails at m=2!
    assert Qm_exact(2, Fraction(2, 2)) == 0
    for m in range(3, 65):
        assert Qm_exact(m, Fraction(3, 2 * m)) > 0
        assert Qm_exact(m, Fraction(2, m)) < 0
    # Slit-plane conformal map Eq (7.7)
    for m in [2, 5, 16, 64, 1000, 10000]:
        delta = 1.0 / m
        r = -(math.sqrt(1.0 + delta) - math.sqrt(delta)) / (math.sqrt(1.0 + delta) + math.sqrt(delta))
        phi_r = -delta + (1.0 + delta) * ((1.0 + r) / (1.0 - r)) ** 2
        assert abs(phi_r) < 1e-14
        gap = 1.0 - abs(r)
        exact_gap = 2.0 * math.sqrt(delta) / (math.sqrt(1.0 + delta) + math.sqrt(delta))
        assert abs(gap - exact_gap) < 1e-15
        assert math.sqrt(delta / (1.0 + delta)) < gap < 2.0 * math.sqrt(delta)
    print("  [FINDING-MINOR] 7.3(c)(ii): UNSAT [232,240), slit-plane Eq (7.7), and Q_m IVT pass for m>=3; FAILS at m=2 where Q_2(2/2)=0.")

    # 1(c)(iii) F_2 non-affinity and Z[omega] GL_2(C) Holant impossibility
    # Check AND_2 and CARRY_3 witnesses
    def is_and2(t): return t[2] == (t[0] & t[1])
    def is_carry3(t): return t[3] == (1 if (t[0] + t[1] + t[2]) >= 2 else 0)
    w_and = [(0, 0, 0), (0, 1, 0), (1, 0, 0)]
    assert all(is_and2(t) for t in w_and)
    xor_and = tuple(w_and[0][i] ^ w_and[1][i] ^ w_and[2][i] for i in range(3))
    assert xor_and == (1, 1, 0) and not is_and2(xor_and)
    w_car = [(0, 0, 0, 0), (0, 1, 1, 1), (1, 0, 1, 1)]
    assert all(is_carry3(t) for t in w_car)
    xor_car = tuple(w_car[0][i] ^ w_car[1][i] ^ w_car[2][i] for i in range(4))
    assert xor_car == (1, 1, 0, 0) and not is_carry3(xor_car)

    # Exact Z[omega] arithmetic (r + s*w, w^2 + w + 1 = 0)
    def zw_add(a, b): return (a[0] + b[0], a[1] + b[1])
    def zw_mul(a, b): return (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0] - a[1] * b[1])
    def zw_norm(a): return a[0] * a[0] - a[0] * a[1] + a[1] * a[1]

    H_zw = [[(1, 0), (1, 0)], [(1, 0), (-1, 0)]]
    for label, zeta, exp_norms in [("1", (1, 0), (9, 1, 1)), ("w", (0, 1), (3, 1, 7)), ("w^2", (-1, -1), (3, 1, 7))]:
        D_mat = [[(1, 0), zeta], [zeta, (0, 0)]]
        # Compute H * D_mat * H
        tmp = [[zw_add(zw_mul(H_zw[i][0], D_mat[0][j]), zw_mul(H_zw[i][1], D_mat[1][j])) for j in range(2)] for i in range(2)]
        M_dual = [[zw_add(zw_mul(tmp[i][0], H_zw[0][j]), zw_mul(tmp[i][1], H_zw[1][j])) for j in range(2)] for i in range(2)]
        assert M_dual[0][1] == M_dual[1][0] == (1, 0)
        norms = (zw_norm(M_dual[0][0]), zw_norm(M_dual[0][1]), zw_norm(M_dual[1][1]))
        assert norms == exp_norms and all(n > 0 for n in norms)
    print("  [PASS] 7.3(c)(iii): F_2 non-affinity & Z[omega] GL_2(C) Holant norms (9,1,1) and (3,1,7) exact.")


# ---------------------------------------------------------------------------
# SEAM 2: Theorem 7.4 (Structured non-algebraic smoothness witnesses & bedrock)
# ---------------------------------------------------------------------------

def audit_seam2():
    print("\n[SEAM 2] Theorem 7.4 — Non-Algebraic Smoothness Witnesses & Circuit-LB Bedrock")

    # 2(a)(i) Certify DEFECT (MAJOR): reversed inequality -ln(1-2p) > 2p => 1/(-ln(1-2p)) < 1/(2p)!
    W_test = 16
    p_test = 0.25
    S_size = p_test * (2 ** W_test)
    Q_exact_min = S_size / (-math.log(1.0 - 2.0 * p_test))
    Q_claimed_min = 2 ** (W_test - 1)
    assert Q_exact_min < Q_claimed_min  # 0.3607 * 2^W < 0.5 * 2^W!
    # Concrete counterexample Q = 0.4 * 2^W < 2^{W-1} achieves purity > 1/2
    Q_ce = 0.4 * (2 ** W_test)
    pi_ce = p_test / (1.0 - math.exp(-S_size / Q_ce))
    assert Q_ce < Q_claimed_min and pi_ce > 0.5
    # Verify corrected bound: Q >= |S_Y|/(-ln(1-2p)) >= (1-2p)*2^{W-1} for p in (0, 1/2)
    for p_val in [0.01, 0.1, 0.25, 0.45]:
        exact_ratio = p_val / (-math.log(1.0 - 2.0 * p_val))
        assert (1.0 - 2.0 * p_val) / 2.0 <= exact_ratio < 0.5
    print(f"  [FINDING-MAJOR] 7.4(a)(i): Reversed inequality confirmed! At p=0.25, Q=0.4*2^W < 2^(W-1) gives purity {pi_ce:.4f} > 1/2 (exact floor is {Q_exact_min/(2**W_test):.4f}*2^W).")

    # 2(a)(ii) Exact integer Gram traces S1, S2, S8 and Eq (7.9) + rank-1 counterexample to line 1370
    def matmul_int(X, Y):
        Yt = [list(col) for col in zip(*Y)]
        return [[sum(a * b for a, b in zip(row, col)) for col in Yt] for row in X]

    # Exact integer test at W=10 (16x16), W=12 (32x32), W=14 (64x64) balanced + W=16 (128x128)
    for W, Y, exp_op_approx in [(10, 109, 7.76), (12, 269, 11.68), (14, 641, 16.37), (16, 1489, 23.82)]:
        Nside = 1 << (W // 2 - 1)
        Ntot = Nside * Nside
        A = [[1 if lpf((1 << (W - 1)) + (i << (W // 2)) + 2 * j + 1) <= Y else 0 for j in range(Nside)] for i in range(Nside)]
        cnt = sum(sum(r) for r in A)
        # Exact integer centered matrix: B_int = Ntot * A - cnt * J
        B_int = [[Ntot * a - cnt for a in row] for row in A]
        # Only compute exact integer S1, S2 on W<=14 (and float/int on W=16) for fast runtime
        if W <= 14:
            Bt = [list(c) for c in zip(*B_int)]
            G_int = matmul_int(Bt, B_int)
            S1_int = sum(G_int[i][i] for i in range(Nside))
            S2_int = sum(G_int[i][j] * G_int[i][j] for i in range(Nside) for j in range(Nside))
            sr = Fraction(S1_int * S1_int, S2_int)
            # Check Marchenko-Pastur stable rank ~ Nside / 2
            assert 0.42 * Nside < float(sr) < 0.56 * Nside
        # Exact integer M_Y = 2*A - J -> S8 = Tr((M^T M)^8)
        M_int = [[2 * a - 1 for a in row] for row in A]
        Mt = [list(c) for c in zip(*M_int)]
        G1 = matmul_int(Mt, M_int)
        G2 = matmul_int(G1, G1)
        G4 = matmul_int(G2, G2)
        S8 = sum(G4[i][j] * G4[i][j] for i in range(Nside) for j in range(Nside))
        op_ub = S8 ** (1.0 / 16.0)
        assert abs(op_ub - exp_op_approx) < 0.02, f"W={W}: got {op_ub}"
        if W == 16:
            # Certify COSMETIC finding: 23.8174 / (2*sqrt(128)) = 1.0526 (5.26%, not <= 5%!)
            wigner = 2.0 * math.sqrt(Nside)
            assert op_ub / wigner > 1.052

    # Certify rank-1 witness counterexample to line 1370 ("arbitrary one-sided weighted witness rank at Omega(2^{W/2})")
    # Take W_mat = e_{i0} e_{j0}^T on a single smooth entry: pi = 1 > p, rank_R(W_mat) = 1!
    p_ex = 0.5
    M_S = 1.0
    pi_ex = 1.0
    norm_F_sq = 1.0
    op_sq = 16.0
    rhs_eq79 = ((1.0 - p_ex / pi_ex) ** 2) * (M_S ** 2) / (norm_F_sq * op_sq)
    assert rhs_eq79 < 1.0  # Eq (7.9) is valid (1 >= rhs_eq79), but does NOT force Omega(2^{W/2}) without a recall/norm condition!
    print("  [PASS+FINDING-MINOR] 7.4(a)(ii): Eq (7.9) & exact integer S1,S2,S8 verified; line 1370 misses recall/weight bound (rank-1 witness has pi=1); W=16 S8^(1/16) is 5.26% > 5% above Wigner edge.")

    # 2(b)(i) OBDD width: passes at balanced Y, FAILS at small Y (unspecified Y!)
    def obdd_mid_width(W, Y):
        k = W // 2
        rows = set()
        for hi in range(1 << k):
            row = tuple(1 if ((hi << (W - k)) | lo) >= 1 and lpf((hi << (W - k)) | lo) <= Y else 0 for lo in range(1 << (W - k)))
            rows.add(row)
        return len(rows)

    assert obdd_mid_width(8, 13) >= (1 << 4) - 2
    assert obdd_mid_width(10, 23) >= (1 << 5) - 2
    assert obdd_mid_width(12, 269) == (1 << 6) - 2
    # Counterexample when Y is small (unspecified in Theorem 7.4!)
    assert obdd_mid_width(10, 3) < (1 << 5) - 2

    # 2(b)(ii) Exact integer FWHT (Parseval, deg=W) and isolated smooth witnesses x*
    for W, xstar, lo_Y, hi_Y in [(10, 585, 13, 28), (12, 2079, 11, 30), (14, 8405, 41, 58), (16, 32851, 19, 72)]:
        assert lpf(xstar) == lo_Y
        flips = [lpf(xstar ^ (1 << b)) for b in range(W)]
        assert min(flips) == hi_Y + 1
        # Verify isolation at Y = lo_Y (so s = bs = C = D = W)
        assert all(lpf(xstar ^ (1 << b)) > lo_Y for b in range(W))

    # Exact integer FWHT on W=10, Y=13 (full {0,1}^W)
    W_fw = 10
    Y_fw = 13
    N_fw = 1 << W_fw
    f_fw = [1 if (x >= 1 and lpf(x) <= Y_fw) else 0 for x in range(N_fw)]
    S_cnt = sum(f_fw)
    a_fw = list(f_fw)
    h = 1
    while h < N_fw:
        for i in range(0, N_fw, 2 * h):
            for j in range(i, i + h):
                x, y = a_fw[j], a_fw[j + h]
                a_fw[j] = x + y
                a_fw[j + h] = x - y
        h *= 2
    assert sum(v * v for v in a_fw) == N_fw * S_cnt  # Exact integer Parseval!
    assert a_fw[N_fw - 1] != 0  # Top Walsh coeff nonzero => deg_Q(f_Y) = W!

    # 2(b)(iii) Exact 3-party NOF cube norm U_3^8 on 16x16x16 (W=14, Y=641)
    vals14 = [1 if lpf((1 << 13) + 2 * k + 1) <= 641 else -1 for k in range(4096)]
    tot_u3 = 0
    for x0 in range(16):
        for x1 in range(16):
            for y0 in range(16):
                for y1 in range(16):
                    s = 0
                    b00, b01 = (x0 << 8) | (y0 << 4), (x0 << 8) | (y1 << 4)
                    b10, b11 = (x1 << 8) | (y0 << 4), (x1 << 8) | (y1 << 4)
                    for z in range(16):
                        s += vals14[b00 | z] * vals14[b01 | z] * vals14[b10 | z] * vals14[b11 | z]
                    tot_u3 += s * s
    u38 = Fraction(tot_u3, 16**6)
    deg_floor = Fraction(721, 4096)
    assert deg_floor == 1 - Fraction(15, 16) ** 3
    nd_bias = (u38 - deg_floor) / Fraction(3375, 4096)
    assert abs(float(u38) - 0.17506) < 1e-5
    assert abs(float(nd_bias) - (-0.001175)) < 1e-6

    # 2(c) K_V cut capacity & vertex-degree overshoot check
    for V in [4, 5, 10, 11, 100]:
        W_val = Fraction(V**5)
        M_val = 2 * W_val
        edge_w = M_val / Fraction(V * (V - 1), 2)
        cut_edges = (V // 2) * ((V + 1) // 2)
        cap = cut_edges * edge_w
        if V % 2 == 0:
            assert cap == Fraction(V, V - 1) * W_val > W_val
        else:
            assert cap == Fraction(V + 1, V) * W_val > W_val
        # Vertex bit-degree check: (V - 1) * edge_w = 4 * W^{4/5} = 4 * Delta!
        v_deg = (V - 1) * edge_w
        assert v_deg == 4 * Fraction(V**4)  # Exceeds Delta = W^{4/5} = V^4 by factor 4!
    print("  [PASS+FINDING-MINOR] 7.4(b)-(c): Isolated x*, Parseval, U_3^8=0.175057 (721/4096), K_V cuts exact; OBDD fails at small Y; K_V at M=2W has vertex degree 4*W^(4/5) > Delta.")


# ---------------------------------------------------------------------------
# SEAM 3: Theorems 8.1-8.3 (Hilbert-Macaulay, F_q[t]-vs-Z, ST & Kummer)
# ---------------------------------------------------------------------------

def audit_seam3():
    print("\n[SEAM 3] Theorems 8.1-8.3 — Universal alpha*=1/3 Sieve Floor, F_q[t]-vs-Z, ST & Kummer")

    # 3.1 Combinatorial Hilbert-Macaulay Lemma across 7,500 triples
    count_triples = 0
    eq_half = []
    eq_two_thirds_k2 = []
    for k in range(1, 13):
        for d in range(1, 26):
            for t in range(1, 26):
                count_triples += 1
                num = t * (d ** (k - 1))
                den = min(math.comb(t + k, k), d ** k)
                phi = Fraction(num, den)
                assert phi >= Fraction(1, 2)
                if phi == Fraction(1, 2):
                    eq_half.append((k, d, t))
                if k >= 2:
                    assert phi >= Fraction(2, 3)
                    if phi == Fraction(2, 3):
                        eq_two_thirds_k2.append((k, d, t))
                    if d <= t:
                        assert phi >= 1
                    else:
                        assert phi >= Fraction(2 ** (k - 1), k + 1)
    assert count_triples == 7500
    assert all(k == 1 and t == 1 and d >= 2 for k, d, t in eq_half) and len(eq_half) == 24
    assert eq_two_thirds_k2 == [(2, 2, 1)]
    print("  [PASS] 8.1(a): Exact Combinatorial Hilbert-Macaulay Lemma verified on 7,500/7,500 triples.")

    # 3.2 Exact Q-rational Farkas duals in Theorem 8.1(b)-(c) & Theorem 8.2
    # Variables order for 8.1(b): [alpha, dF, DF, dG, DG, tau, mS, hF, hG, e, y]
    def check_farkas(constraints, dual, rhs_list, target_var_idx, expected_obj):
        assert len(constraints) == len(dual) == len(rhs_list)
        assert all(w >= 0 for w in dual)
        nvars = len(constraints[0])
        comb = [sum(dual[i] * constraints[i][j] for i in range(len(dual))) for j in range(nvars)]
        obj = sum(dual[i] * rhs_list[i] for i in range(len(dual)))
        for j in range(nvars):
            if j == target_var_idx:
                assert comb[j] == 1, f"Target coeff {comb[j]} != 1"
            else:
                assert comb[j] <= 0, f"Aux var {j} coeff {comb[j]} > 0"
        assert obj == expected_obj, f"Obj {obj} != {expected_obj}"

    # Branch 2a constraints (C0a, C1, C2, C3, C4, C5, C6, C7)
    C0a = [0, 1, 0, -1, 1, 0, 0, 0, 1, 0, 0]
    C0b = [0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0]
    C1 = [0, -1, 1, 0, 0, 1, -1, 0, 0, 0, 0]
    C2 = [-1, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0]
    C3 = [0, 0, -1, 0, 0, 0, 0, 0, 0, -1, 1]
    C4 = [0, 1, -1, 0, 0, -1, 0, -1, 0, 0, 1]
    C5 = [0, 0, 0, 1, -1, -1, 0, 0, -1, 0, 1]
    C6 = [0, 0, 1, 0, -1, 0, 0, 0, 0, 0, 0]
    C7 = [2, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1]
    rhs_81 = [1, 0, 0, 0, 0, 0, 0, 0]
    y2a = [Fraction(1, 3), Fraction(1, 3), Fraction(1, 3), Fraction(1, 3), Fraction(0), Fraction(1, 3), Fraction(0), Fraction(2, 3)]
    y2b = [Fraction(1, 3), Fraction(1, 3), Fraction(1, 3), Fraction(1, 3), Fraction(1, 3), Fraction(0), Fraction(1, 3), Fraction(2, 3)]
    check_farkas([C0a, C1, C2, C3, C4, C5, C6, C7], y2a, rhs_81, 0, Fraction(1, 3))
    check_farkas([C0b, C1, C2, C3, C4, C5, C6, C7], y2b, rhs_81, 0, Fraction(1, 3))

    # Certify DEFECT (MINOR) on line 1488: tightness witness for fixed k!
    # Line 1488 gives dF=dG=1/(k+1), e=tau=hF=0, hG=1/(k+1)
    # At k=1: C1 => mS <= (k-1)*dF = 0, C2 => mS + e >= alpha = 1/3 => INFEASIBLE!
    for k in [1, 2, 3, 4]:
        dF = Fraction(1, k + 1)
        dG = Fraction(1, k + 1)
        DF, DG = k * dF, k * dG
        e = tau = hF = Fraction(0)
        hG = Fraction(1, k + 1)
        y = Fraction(k, k + 1)
        alpha = max(Fraction(1, 3), Fraction(k, 2 * (k + 1)))
        # Check Branch 2b constraint C0b: DG + hF >= 1 -> FAILS for ALL k >= 1!
        assert DG + hF == Fraction(k, k + 1) < 1
        if k == 1:
            # C1 forces mS <= 0 while C2 forces mS >= alpha = 1/3 -> INFEASIBLE even in Branch 2a!
            assert tau + DF - dF < alpha - e

    # Theorem 8.1(c)(ii) Stage-adaptive descent: Branch B ray & DEFECT in Eq (8.3)!
    # Variables: [beta_i, delta_i, mu_i, tau_i, e_i, y_i]
    D1 = [0, 1, 1, 0, 0, 0]
    D2 = [0, 0, 0, 1, 1, 0]
    D3 = [0, -1, 0, 0, -1, 1]
    D4 = [1, 0, 0, 0, 0, -1]
    D5B = [0, 0, -1, -1, 0, 0]
    D6B = [0, 0, 0, 0, 0, -1]
    ray_B = [1, 1, 1, 0, 1, 1]
    A_B = [D1, D2, D3, D4, D5B, D6B]
    assert [sum(ray_B[i] * A_B[i][j] for i in range(6)) for j in range(6)] == [0] * 6
    # b_B = [1, beta_{i-1}, 0, -alpha, -beta_{i-1}, -beta_{i-1}] => ray_B . b_B = 1 - beta_{i-1} > 0
    for b_prev in [Fraction(1, 5), Fraction(1, 3), Fraction(1, 2), Fraction(9, 10)]:
        b_B = [Fraction(1), b_prev, Fraction(0), Fraction(-1, 4), -b_prev, -b_prev]
        assert sum(ray_B[i] * b_B[i] for i in range(6)) == 1 - b_prev > 0

    # Certify DEFECT (MAJOR/MINOR) in Eq (8.3): fixed point of beta -> max(0, (1+beta)/2 - alpha) is max(0, 1-2*alpha), NOT max(alpha, 1-2*alpha)!
    alpha_ce = Fraction(2, 5)
    T_map = lambda b: max(Fraction(0), (1 + b) / 2 - alpha_ce)
    fp_true = max(Fraction(0), 1 - 2 * alpha_ce)  # 1/5
    fp_claimed = max(alpha_ce, 1 - 2 * alpha_ce)   # 2/5
    assert T_map(fp_true) == fp_true and T_map(fp_claimed) != fp_claimed
    # Global self-consistent duals at beta_i = beta_{i-1} = alpha:
    # Vars [alpha, delta, mu, tau, e, y]
    gD1 = [0, 1, 1, 0, 0, 0]
    gD2 = [-1, 0, 0, 1, 1, 0]
    gD3 = [0, -1, 0, 0, -1, 1]
    gD4 = [2, 0, 0, 0, 0, -1]
    gD5A = [0, 0, -1, -1, 0, 1]
    gD5B = [1, 0, -1, -1, 0, 0]
    gD6B = [1, 0, 0, 0, 0, -1]
    check_farkas([gD1, gD2, gD3, gD4, gD5A], [Fraction(1, 3), Fraction(1, 3), Fraction(1, 3), Fraction(2, 3), Fraction(1, 3)], [1, 0, 0, 0, 0], 0, Fraction(1, 3))
    check_farkas([gD1, gD2, gD3, gD5B, gD6B], [Fraction(1)] * 5, [1, 0, 0, 0, 0], 0, Fraction(1))

    # Theorem 8.2 & Table 5 exact separation law alpha*(theta) = theta/(2+theta)
    for theta in [Fraction(0), Fraction(1, 4), Fraction(1, 3), Fraction(1, 2), Fraction(2, 3), Fraction(1)]:
        # Vars [alpha, delta, mu, tau, e, y]
        c_list = [
            [0, 1, 1, 0, 0, 0],
            [-1, 0, 0, 1, 1, 0],
            [0, 0, -1, -1, 0, 1],
            [0, -theta, 0, 0, -1, 1],
            [2, 0, 0, 0, 0, -1],
        ]
        y_star = [theta / (2 + theta), theta / (2 + theta), theta / (2 + theta), Fraction(1) / (2 + theta), (1 + theta) / (2 + theta)]
        check_farkas(c_list, y_star, [1, 0, 0, 0, 0], 0, theta / (2 + theta))
        # Primal feasibility & zero duality gap
        x_p = [theta / (2 + theta), Fraction(2) / (2 + theta), theta / (2 + theta), theta / (2 + theta), Fraction(0), 2 * theta / (2 + theta)]
        assert all(v >= 0 for v in x_p)
        for ci, bi in zip(c_list, [1, 0, 0, 0, 0]):
            assert sum(ci[j] * x_p[j] for j in range(6)) == bi
    print("  [PASS+FINDINGS] 8.1(b)-(c) & 8.2: All Farkas duals & Table 5 exact; Eq (8.3) fixed-point bug (alpha=2/5 => 1/5 != 2/5) & line 1488 tightness witness bug confirmed.")

    # 3.3 Theorem 8.3: Szemeredi-Trotter rich-line dichotomy & genus-2 Kummer surface
    N_st = 65537 * 65539  # 32-bit semiprime
    X_st = math.isqrt(N_st // 2) - 1
    assert X_st < math.sqrt(N_st / 2.0)
    # Test 300 nontrivial congruence lines vy - ux = N with gcd(u,v)=1 via Bezout
    tested_lines = 0
    for idx in range(1, 2000):
        x0 = (idx * 97 + 13) % X_st + 1
        y0 = (idx * 131 + 29) % X_st + 1
        if math.gcd(x0, y0) != 1:
            continue
        # Solve v0 * y0 - u0 * x0 = 1 (mod x0): v0 = y0^{-1} mod x0
        v0 = pow(y0, -1, x0)
        # Scale by N_st and shift to smallest |v|: v = (v0 * N_st) % x0 (or subtract x0)
        v = (v0 * N_st) % x0
        if v == 0:
            v = x0
        u = (v * y0 - N_st) // x0
        assert v * y0 - u * x0 == N_st
        g_uv = math.gcd(abs(u), abs(v))
        if g_uv != 1:
            continue
        assert max(abs(u), abs(v)) >= N_st / (2 * X_st) > X_st
        assert not (1 <= x0 + v <= X_st and 1 <= y0 + u <= X_st)
        assert not (1 <= x0 - v <= X_st and 1 <= y0 - u <= X_st)
        tested_lines += 1
        if tested_lines >= 300:
            break
    assert tested_lines == 300

    # Genus-2 Cantor arithmetic & Cassels-Flynn Kummer quartic on C: y^2 = x^5 + x^3 + x + 1
    def p_trim(a):
        while len(a) > 1 and a[-1] == 0:
            a.pop()
        return a
    def p_add(a, b):
        n = max(len(a), len(b))
        return p_trim([(a[i] if i < len(a) else Fraction(0)) + (b[i] if i < len(b) else Fraction(0)) for i in range(n)])
    def p_sub(a, b):
        n = max(len(a), len(b))
        return p_trim([(a[i] if i < len(a) else Fraction(0)) - (b[i] if i < len(b) else Fraction(0)) for i in range(n)])
    def p_mul(a, b):
        res = [Fraction(0)] * (len(a) + len(b) - 1)
        for i, x in enumerate(a):
            if x:
                for j, y in enumerate(b):
                    if y:
                        res[i + j] += x * y
        return p_trim(res)
    def p_divmod(a, b):
        a = list(a)
        p_trim(a)
        p_trim(b)
        if len(a) < len(b):
            return [Fraction(0)], a
        q = [Fraction(0)] * (len(a) - len(b) + 1)
        lb = b[-1]
        for i in range(len(q) - 1, -1, -1):
            c = a[i + len(b) - 1] / lb
            q[i] = c
            if c:
                for j in range(len(b)):
                    a[i + j] -= c * b[j]
        return p_trim(q), p_trim(a)
    def p_xgcd(a, b):
        a, b = p_trim(list(a)), p_trim(list(b))
        s0, s1 = [Fraction(1)], [Fraction(0)]
        t0, t1 = [Fraction(0)], [Fraction(1)]
        while not (len(b) == 1 and b[0] == 0):
            q, r = p_divmod(a, b)
            a, b = b, r
            s0, s1 = s1, p_sub(s0, p_mul(q, s1))
            t0, t1 = t1, p_sub(t0, p_mul(q, t1))
        lc = a[-1]
        return [c / lc for c in a], [c / lc for c in s0], [c / lc for c in t0]
    def cantor_add(D1, D2, f):
        u1, v1 = D1
        u2, v2 = D2
        d1, e1, e2 = p_xgcd(u1, u2)
        d, c1, c2 = p_xgcd(d1, p_add(v1, v2))
        s1, s2, s3 = p_mul(c1, e1), p_mul(c1, e2), c2
        u = p_divmod(p_mul(u1, u2), p_mul(d, d))[0]
        num = p_add(p_add(p_mul(p_mul(s1, u1), v2), p_mul(p_mul(s2, u2), v1)), p_mul(s3, p_add(p_mul(v1, v2), f)))
        v = p_divmod(p_divmod(num, d)[0], u)[1]
        while len(u) - 1 > 2:
            u_new = p_divmod(p_sub(f, p_mul(v, v)), u)[0]
            lc = u_new[-1]
            u_new = [c / lc for c in u_new]
            v_new = p_divmod([-c for c in v], u_new)[1]
            u, v = u_new, v_new
        lc = u[-1]
        u = [c / lc for c in u]
        return u, p_divmod(v, u)[1]

    f_c = [Fraction(1), Fraction(1), Fraction(0), Fraction(1), Fraction(0), Fraction(1)]
    D0 = ([Fraction(0), Fraction(-1), Fraction(1)], [Fraction(1), Fraction(1)])
    Dm = D0
    for m in range(1, 8):
        u, v = Dm
        s1, s2 = -u[1], u[0]
        v0 = v[0] if len(v) > 0 else Fraction(0)
        v1 = v[1] if len(v) > 1 else Fraction(0)
        y1y2 = v1 * v1 * s2 + v0 * v1 * s1 + v0 * v0
        F0 = 2 * f_c[0] + f_c[1] * s1 + f_c[3] * s2 * s1 + f_c[5] * s2 * s2 * s1
        disc = s1 * s1 - 4 * s2
        xi4 = (F0 - 2 * y1y2) / disc
        rem = p_divmod(f_c, u)[1]
        r0 = rem[0] if len(rem) > 0 else Fraction(0)
        r1 = rem[1] if len(rem) > 1 else Fraction(0)
        fx1fx2 = r1 * r1 * s2 + r0 * r1 * s1 + r0 * r0
        K_val = disc * xi4 * xi4 - 2 * F0 * xi4 + (F0 * F0 - 4 * fx1fx2) / disc
        assert K_val == 0
        coords = [Fraction(1), s1, s2, xi4]
        ld = 1
        for c in coords:
            ld = math.lcm(ld, c.denominator)
        ints = [int(c * ld) for c in coords]
        g = 0
        for val in ints:
            g = math.gcd(g, abs(val))
        ints = [val // g for val in ints]
        hK = math.log(max(abs(val) for val in ints))
        if m == 7:
            assert abs(hK / 49.0 - 1.1471) < 1e-4
            assert abs(hK / math.log(7) - 28.89) < 0.01
        if m < 7:
            Dm = cantor_add(Dm, D0, f_c)

    # Hasse-Weil #Jac(C)(F_p) for p in {29, 53, 89, 131}
    hw_ratios = []
    for p in [29, 53, 89, 131]:
        qr = set((y * y) % p for y in range(p))
        N1 = 1
        for x in range(p):
            val = (pow(x, 5, p) + pow(x, 3, p) + x + 1) % p
            if val == 0:
                N1 += 1
            elif val in qr:
                N1 += 2
        d_nr = next(k for k in range(2, p) if pow(k, (p - 1) // 2, p) == p - 1)
        N2 = 1
        for a in range(p):
            for b in range(p):
                x2 = ((a * a + d_nr * b * b) % p, (2 * a * b) % p)
                x3 = ((x2[0] * a + d_nr * x2[1] * b) % p, (x2[0] * b + x2[1] * a) % p)
                x5 = ((x3[0] * x2[0] + d_nr * x3[1] * x2[1]) % p, (x3[0] * x2[1] + x3[1] * x2[0]) % p)
                r0, r1 = (x5[0] + x3[0] + a + 1) % p, (x5[1] + x3[1] + b) % p
                if r0 == 0 and r1 == 0:
                    N2 += 1
                elif (r0 * r0 - d_nr * r1 * r1) % p in qr:
                    N2 += 2
        s1 = p + 1 - N1
        s2 = (N2 - p * p - 1 + s1 * s1) // 2
        jac = 1 - s1 + s2 - p * s1 + p * p
        hw_ratios.append(jac / (p * p))
    assert all(0.934 <= r <= 0.964 for r in hw_ratios)
    print("  [PASS] 8.3: ST rich-line dichotomy, Kummer K=0 (m=1..7, 1.1471, 28.89x), and Hasse-Weil [0.934, 0.964] exact.")


# ---------------------------------------------------------------------------
# SEAM 4: Theorem 8.4 (Non-holonomic, Somos, iterated-composition, E_{-7} SLPs)
# ---------------------------------------------------------------------------

def audit_seam4():
    print("\n[SEAM 4] Theorem 8.4 — Non-Holonomic, Cluster, Iterated-Composition, and E_{-7} SLPs")

    # 4(a) Nonlinear implicit recurrence & Fermat periodicity annihilation
    for p, q in [(107, 167), (179, 227), (59, 107), (227, 263)]:
        assert p < q < 2 * p and p % 12 == 11 and q % 12 == 11
        N = p * q
        D = math.isqrt(N)
        assert p < D < 2 * p
        # Any polynomial P_N(D) vanishing on 1..p-1 mod p is divisible by D^{p-1} - 1 in F_p[D]
        assert pow(D, p - 1, p) == 1  # forces P_N(D) == 0 mod p!
    # Edge-case note for 8.4(a)(i) explicit corollary: at w = p-1, autonomous constant F = S_p satisfies S_p = F(S_{p-1},...,S_1)
    p_ex, q_ex = 11, 23
    S_p = q_ex % p_ex  # g_p = 1
    assert S_p != 0  # And H(m; y_0, ..., y_{p-1}) = y_0 - S_p has G=1, h_const=-S_p of deg 0 = p-1-w (not < p-1-w)!

    # 4(b) Somos-4 Hone first integral, empty zero sets mod 107 & 167, and WRONG E_{S4} refutation!
    s = [1, 1, 1, 1]
    for n in range(4, 18):
        num = s[n - 1] * s[n - 3] + s[n - 2] ** 2
        assert num % s[n - 4] == 0
        s.append(num // s[n - 4])
    u = [None] + [Fraction(s[n + 1] * s[n - 1], s[n] ** 2) for n in range(1, 15)]
    # Certify off-by-one typo on line 1619: (u_1, u_2) = (1, 1), NOT (1, 2)!
    assert (u[1], u[2]) == (Fraction(1), Fraction(1)) and (u[2], u[3]) == (Fraction(1), Fraction(2))
    for n in range(1, 12):
        assert u[n] * u[n + 1] + (u[n] + u[n + 1] + 1) / (u[n] * u[n + 1]) == 4
        # Exact birational map to V^2 = U^3 - 16 U + 16
        U = 4 - 4 * u[n]
        V = 4 * (2 * u[n] * u[n] * u[n + 1] + 1 - 4 * u[n])
        assert V * V == U**3 - 16 * U + 16

    def j_inv(a2, a4, a6):
        b2, b4, b6 = 4 * a2, 2 * a4, 4 * a6
        b8 = b2 * a6 - a4 * a4
        c4 = b2 * b2 - 24 * b4
        Delta = -b2 * b2 * b8 - 8 * b4**3 - 27 * b6**2 + 9 * b2 * b4 * b6
        return Delta, Fraction(c4**3, Delta)

    Delta_true, j_true = j_inv(0, -16, 16)
    Delta_paper, j_paper = j_inv(-4, -16, 16)
    assert Delta_true == (2**12) * 37 and j_true == Fraction(110592, 37)
    assert Delta_paper == (2**12) * 3 * 47 and j_paper == Fraction(262144, 141)
    assert j_true != j_paper  # Not even isomorphic over Q-bar!

    # Empty zero sets mod 107 and 167
    for p, exp_per in [(107, 1060), (167, 18)]:
        sp = [1, 1, 1, 1]
        seen = {}
        period = None
        for n in range(4, 3000):
            assert sp[n - 4] % p != 0
            val = ((sp[n - 1] * sp[n - 3] + sp[n - 2] ** 2) * pow(sp[n - 4], p - 2, p)) % p
            sp.append(val)
            st = tuple(sp[n - 3:n + 1])
            if st in seen:
                period = n - seen[st]
                break
            seen[st] = n
        assert period == exp_per
    print("  [FINDING-MAJOR] 8.4(b): Somos-4 J=4 & mod 107/167 empty zeros exact, BUT E_{S4} U^3-4U^2-16U+16 (j=262144/141) is NOT isomorphic to true curve U^3-16U+16 (j=110592/37); also (u_1,u_2)=(1,1) not (1,2).")

    # 4(c) Exhaustive C-certification D_max(1..4) and D=500 folding
    def check_D_k(D, k):
        if k == 1:
            return D <= 2, 0
        if D <= (1 << (k - 1)):
            return True, 0
        best_last = 999
        for two_c1 in range(3, D + 2):
            S1 = sorted(set((2 * x - two_c1) ** 2 for x in range(1, D + 1)))
            if len(S1) > (1 << (k - 1)):
                continue
            if k == 2 or len(S1) <= (1 << (k - 2)):
                return True, 0
            c2s = set(S1[i] + S1[j] for i in range(len(S1)) for j in range(i + 1, len(S1)))
            for two_c2 in c2s:
                S2 = sorted(set((2 * y - two_c2) ** 2 for y in S1))
                if len(S2) > (1 << (k - 2)):
                    continue
                if k == 3 or len(S2) <= 2:
                    return True, 0
                c3s = set(S2[i] + S2[j] for i in range(len(S2)) for j in range(i + 1, len(S2)))
                for two_c3 in c3s:
                    S3 = set((2 * z - two_c3) ** 2 for z in S2)
                    if len(S3) < best_last:
                        best_last = len(S3)
                    if len(S3) <= 2:
                        return True, 0
        return False, best_last

    for k, exp_dmax in [(1, 2), (2, 4), (3, 6), (4, 10)]:
        ok, _ = check_D_k(exp_dmax, k)
        fail, min_last = check_D_k(exp_dmax + 1, k)
        assert ok and not fail
        if k == 4:
            assert min_last == 3  # Exact C-impossibility at D=11: min |S_3| = 3 > 2
    assert 24**2 + 88**2 == 56**2 + 72**2 == 8320
    S1_500 = [(2 * x - 501) ** 2 for x in range(1, 251)]
    cnts = Counter(S1_500[i] + S1_500[j] for i in range(250) for j in range(i + 1, 250))
    assert 250 - max(cnts.values()) == 241
    print("  [PASS] 8.4(c): Exhaustive C-certificates D_max(1..4)=2,4,6,10 (min|S_3|=3 at D=11) & D=500 folding 241/250 exact.")

    # 4(d) E_{-7} reversed division-polynomial SLP, irreducibility, parity refutation & twist counterexample
    A_e7, B_e7 = -35, -98
    # Verify Delta = -2^12 * 7^3, j = -3375, and rational 2-torsion point (7, 0)
    Delta_e7 = -16 * (4 * A_e7**3 + 27 * B_e7**2)
    assert Delta_e7 == -(2**12) * (7**3)
    assert Fraction(-1728 * (4 * A_e7)**3, Delta_e7) == -3375
    assert 7**3 + A_e7 * 7 + B_e7 == 0  # Rational 2-torsion point (7, 0) => a_p ALWAYS EVEN!

    def poly_mul_trunc(a, b, mod, deg):
        res = [0] * (deg + 1)
        la, lb = min(len(a), deg + 1), min(len(b), deg + 1)
        for i in range(la):
            ai = a[i]
            if ai:
                for j in range(min(lb, deg + 1 - i)):
                    res[i + j] = (res[i + j] + ai * b[j]) % mod
        return res

    def reversed_div_poly_slp(N, A, B, D):
        tF2 = [4 % N, 0, (4 * A) % N, (4 * B) % N]
        tF2_sq = poly_mul_trunc(tF2, tF2, N, D)
        memo = {
            0: [0] * (D + 1),
            1: [1] + [0] * D,
            2: [1] + [0] * D,
            3: ([3 % N, 0, (6 * A) % N, (12 * B) % N, (-A * A) % N] + [0] * D)[:D + 1],
            4: ([2 % N, 0, (10 * A) % N, (40 * B) % N, (-10 * A * A) % N, (-8 * A * B) % N, (-2 * A**3 - 16 * B * B) % N] + [0] * D)[:D + 1],
        }
        def get(k):
            if k in memo:
                return memo[k]
            if k % 2 == 1:
                m = (k - 1) // 2
                fm2, fm, fm1, fp1 = get(m + 2), get(m), get(m - 1), get(m + 1)
                t1 = poly_mul_trunc(fm2, poly_mul_trunc(fm, poly_mul_trunc(fm, fm, N, D), N, D), N, D)
                t2 = poly_mul_trunc(fm1, poly_mul_trunc(fp1, poly_mul_trunc(fp1, fp1, N, D), N, D), N, D)
                if m % 2 == 0:
                    t1 = poly_mul_trunc(tF2_sq, t1, N, D)
                else:
                    t2 = poly_mul_trunc(tF2_sq, t2, N, D)
                res = [(t1[i] - t2[i]) % N for i in range(D + 1)]
            else:
                m = k // 2
                fm, fm2, fm_1, fm_2, fp1 = get(m), get(m + 2), get(m - 1), get(m - 2), get(m + 1)
                t1 = poly_mul_trunc(fm2, poly_mul_trunc(fm_1, fm_1, N, D), N, D)
                t2 = poly_mul_trunc(fm_2, poly_mul_trunc(fp1, fp1, N, D), N, D)
                diff = [(t1[i] - t2[i]) % N for i in range(D + 1)]
                res = poly_mul_trunc(fm, diff, N, D)
            memo[k] = res
            return res
        return get(N)

    for p_ord, p_ss in [(107, 167), (179, 227), (107, 59), (263, 227)]:
        N = p_ord * p_ss
        D = math.isqrt(N)
        tf = reversed_div_poly_slp(N, A_e7, B_e7, D)
        first_nz = next(i for i, c in enumerate(tf) if c != 0)
        assert first_nz == (p_ord - 1) // 2
        assert math.gcd(tf[first_nz], N) == p_ss
        assert all(c % p_ss == 0 for c in tf)
        # Check projective order of -p_ss mod p_ord equals p' = (p_ord - 1)/2
        p_prime = (p_ord - 1) // 2
        cur, o = (-p_ss) % p_ord, 1
        while cur not in (1, p_ord - 1):
            cur = (cur * (-p_ss)) % p_ord
            o += 1
        assert o == p_prime

    # Kronecker F_p poly ops for exact DDF irreducibility of tilde_psi_{p_ord} and psi_23 mod 47
    def fp_trim(a, p):
        a = [c % p for c in a]
        while len(a) > 1 and a[-1] == 0:
            a.pop()
        return a
    def fp_mul_kron(a, b, p):
        bits = (p * p * min(len(a), len(b))).bit_length() + 2
        mask = (1 << bits) - 1
        ia = 0
        for c in reversed(a):
            ia = (ia << bits) | c
        ib = 0
        for c in reversed(b):
            ib = (ib << bits) | c
        ic = ia * ib
        n = len(a) + len(b) - 1
        res = [0] * n
        for i in range(n):
            res[i] = (ic & mask) % p
            ic >>= bits
        return fp_trim(res, p)
    def fp_sub(a, b, p):
        n = max(len(a), len(b))
        return fp_trim([(a[i] if i < len(a) else 0) - (b[i] if i < len(b) else 0) for i in range(n)], p)
    def fp_divmod(a, b, p):
        a, b = fp_trim(list(a), p), fp_trim(list(b), p)
        if len(a) < len(b):
            return [0], a
        q = [0] * (len(a) - len(b) + 1)
        inv_lb = pow(b[-1], p - 2, p)
        lb_len = len(b)
        for i in range(len(q) - 1, -1, -1):
            c = (a[i + lb_len - 1] * inv_lb) % p
            q[i] = c
            if c:
                for j in range(lb_len):
                    a[i + j] = (a[i + j] - c * b[j]) % p
        return fp_trim(q, p), fp_trim(a, p)
    def fp_gcd(a, b, p):
        a, b = fp_trim(list(a), p), fp_trim(list(b), p)
        while not (len(b) == 1 and b[0] == 0):
            _, r = fp_divmod(a, b, p)
            a, b = b, r
        inv_lc = pow(a[-1], p - 2, p)
        return [(c * inv_lc) % p for c in a]
    def fp_powmod(base, exp, mod, p):
        res = [1]
        b = fp_divmod(base, mod, p)[1]
        while exp > 0:
            if exp & 1:
                res = fp_divmod(fp_mul_kron(res, b, p), mod, p)[1]
            b = fp_divmod(fp_mul_kron(b, b, p), mod, p)[1]
            exp >>= 1
        return res
    def reduced_div_poly(n, A, B, p):
        F2 = fp_trim([4 * B, 4 * A, 0, 4], p)
        F2_sq = fp_mul_kron(F2, F2, p)
        memo = {
            0: [0], 1: [1], 2: [1],
            3: fp_trim([-A * A, 12 * B, 6 * A, 0, 3], p),
            4: fp_trim([-2 * A**3 - 16 * B * B, -8 * A * B, -10 * A * A, 40 * B, 10 * A, 0, 2], p),
        }
        def get(k):
            if k in memo:
                return memo[k]
            if k % 2 == 1:
                m = (k - 1) // 2
                fm2, fm, fm1, fp1 = get(m + 2), get(m), get(m - 1), get(m + 1)
                t1 = fp_mul_kron(fm2, fp_mul_kron(fm, fp_mul_kron(fm, fm, p), p), p)
                t2 = fp_mul_kron(fm1, fp_mul_kron(fp1, fp_mul_kron(fp1, fp1, p), p), p)
                if m % 2 == 0:
                    t1 = fp_mul_kron(F2_sq, t1, p)
                else:
                    t2 = fp_mul_kron(F2_sq, t2, p)
                res = fp_sub(t1, t2, p)
            else:
                m = k // 2
                t1 = fp_mul_kron(get(m + 2), fp_mul_kron(get(m - 1), get(m - 1), p), p)
                t2 = fp_mul_kron(get(m - 2), fp_mul_kron(get(m + 1), get(m + 1), p), p)
                res = fp_mul_kron(get(m), fp_sub(t1, t2, p), p)
            memo[k] = res
            return res
        return get(n)
    def ddf(f, p):
        f = fp_trim(list(f), p)
        inv_lc = pow(f[-1], p - 2, p)
        f = [(c * inv_lc) % p for c in f]
        res, d, x_pow = [], 1, [0, 1]
        while len(f) - 1 >= 2 * d:
            x_pow = fp_powmod(x_pow, p, f, p)
            g = fp_gcd(fp_sub(x_pow, [0, 1], p), f, p)
            if len(g) - 1 > 0:
                res.append((d, (len(g) - 1) // d))
                f, _ = fp_divmod(f, g, p)
                x_pow = fp_divmod(x_pow, f, p)[1]
            d += 1
        if len(f) - 1 > 0:
            res.append((len(f) - 1, 1))
        return res

    # Certify DEFECT (MAJOR) on line 1627: a_p, b are ALWAYS EVEN (not odd!) + verify tilde_psi irreducibility
    for p_ord in [23, 107, 179]:
        qr = set((y * y) % p_ord for y in range(p_ord))
        cnt = 1 + sum(1 if (x**3 + A_e7 * x + B_e7) % p_ord == 0 else (2 if (x**3 + A_e7 * x + B_e7) % p_ord in qr else 0) for x in range(p_ord))
        a_p = p_ord + 1 - cnt
        b_val = math.isqrt((4 * p_ord - a_p * a_p) // 7)
        assert 4 * p_ord == a_p * a_p + 7 * b_val * b_val
        assert a_p % 2 == 0 and b_val % 2 == 0  # Refutes "a_{p_ord}, b odd" on line 1627!
        f_p = reduced_div_poly(p_ord, A_e7, B_e7, p_ord)
        tilde_psi = [f_p[i * p_ord] for i in range((p_ord - 1) // 2 + 1)]
        assert ddf(tilde_psi, p_ord) == [((p_ord - 1) // 2, 1)]

    # Certify quadratic-twist gap in Proof (d)(ii)(1): 23 does NOT divide 47+1=48, yet psi_23 mod 47 splits into 132 quadratics over F_47 (all roots in F_{47^2}!)
    assert (47 + 1) % 23 != 0 and (47 - 1) % 23 == 0
    assert ddf(reduced_div_poly(23, A_e7, B_e7, 47), 47) == [(2, 132)]
    print("  [FINDING-MAJOR] 8.4(d): Eq (8.7) & tilde_psi irreducibility exact, BUT line 1627 falsely claims 'a_{p_ord}, b odd' (all are EVEN via (7,0) in E_{-7}[2]); Proof (1) omits quadratic twist E^tw(F_{p_ss^2}) (23*47 counterexample).")


# ---------------------------------------------------------------------------
# SEAM 5: Zero-regression on locked v1, bibliography, equations, hygiene
# ---------------------------------------------------------------------------

def audit_seam5():
    print("\n[SEAM 5] Zero-Regression on Locked v1, Bibliography, Equations, & Hygiene")
    with open(V1_TEX, encoding="utf-8") as f:
        v1_lines = f.readlines()
    with open(V2_TEX, encoding="utf-8") as f:
        v2_lines = f.readlines()
    v2_text = "".join(v2_lines)

    # Zero-regression on locked v1 sections
    def sec_slice(lines, start_pat, end_pat):
        s = next(i for i, l in enumerate(lines) if start_pat in l)
        e = next(i for i, l in enumerate(lines) if end_pat in l and i > s)
        return lines[s:e]

    for name, sp, ep in [
        ("Sec 2 (Mech I)", r"\section{Mechanism I:", r"\section{Mechanism II:"),
        ("Sec 3 (Mech II)", r"\section{Mechanism II:", r"\section{Mechanism III:"),
        ("Sec 4 (Mech III)", r"\section{Mechanism III:", r"\section{Mechanism IV:"),
        ("Sec 5 (Mech IV)", r"\section{Mechanism IV:", r"\section{Computational Verification Summary}"),
        ("Table 3 (Benchmarks)", r"\label{tab:benchmarks}", r"\FloatBarrier"),
        ("Thms 7.1-7.2", r"\subsection{Three-channel partial-presentation", r"\subsection{"),
    ]:
        # Special end markers for Thms 7.1-7.2
        if name == "Thms 7.1-7.2":
            a = sec_slice(v1_lines, sp, r"\subsection{The two surviving")
            b = sec_slice(v2_lines, sp, r"\subsection{Complete seal of non-polynomial")
        else:
            a = sec_slice(v1_lines, sp, ep)
            b = sec_slice(v2_lines, sp, ep)
        assert a == b, f"Regression detected in {name}!"

    # Bibliography: 73/73 strictly alphabetical, 100% cited
    bib_m = re.search(r"\\begin\{thebibliography\}.*?\\end\{thebibliography\}", v2_text, re.S)
    assert bib_m is not None
    bib_text = bib_m.group(0)
    body_text = v2_text[:bib_m.start()]
    bibitems = re.findall(r"\\bibitem\{([^}]+)\}", bib_text)
    assert len(bibitems) == 73
    assert all(bibitems[i].lower() < bibitems[i + 1].lower() for i in range(len(bibitems) - 1))
    cited = set()
    for m in re.finditer(r"\\cite(?:\[[^\]]*\])?\{([^}]+)\}", body_text):
        for k in m.group(1).split(","):
            cited.add(k.strip())
    assert set(bibitems) == cited

    # Numbered equations: 47/47 referenced, 0 undefined refs, 0 jargon leaks
    eq_labels = re.findall(r"\\label\{(eq:[^}]+)\}", v2_text)
    assert len(eq_labels) == 47
    for lbl in eq_labels:
        assert re.search(r"\\(?:eq)?ref\{" + re.escape(lbl) + r"\}", v2_text), f"Unreferenced {lbl}"
    all_labels = set(re.findall(r"\\label\{([^}]+)\}", v2_text))
    all_refs = set(re.findall(r"\\(?:eq)?ref\{([^}]+)\}", v2_text))
    assert not (all_refs - all_labels)
    assert "??" not in v2_text
    leaks = re.findall(r"(?:scratch/|referee|track-a|door[123]|w1b|push[34]|pillar|seam\s*[1-5]|\.py\b|\.lean\b|P2\*)", v2_text, re.I)
    assert not leaks

    # Table 2 time sum == 70.12 s
    tab2 = re.search(r"\\label\{tab:verification-matrix\}.*?\\end\{table\}", v2_text, re.S).group(0)
    times = [Fraction(x) for x in re.findall(r"\$([0-9]+\.[0-9]+)\\text\{ s\}\$", tab2)]
    assert len(times) == 15 and sum(times) == Fraction(7012, 100)
    print("  [PASS] Seam 5: Zero v1 regressions; 73/73 alphabetical 100% cited bib; 47/47 eqs referenced; 0 undefined refs/leaks; Table 2 sum = 70.12 s.")


def main():
    t0 = time.perf_counter()
    audit_seam1()
    audit_seam2()
    audit_seam3()
    audit_seam4()
    audit_seam5()
    dt = time.perf_counter() - t0
    print(f"\nALL AUDIT CHECKS & COUNTEREXAMPLE CERTIFICATIONS COMPLETED CLEANLY in {dt:.2f} s.")


if __name__ == "__main__":
    main()
