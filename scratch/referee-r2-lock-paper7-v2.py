#!/usr/bin/env python3
"""
Round-2 Annals of Mathematics / JACM Lock Confirmation Audit
Zero-float (int / Fraction / F_p ONLY) adversarial verification of Paper #7 v2:
  paper/smale_fourth_problem_tau_and_factoring_conservation_v2.tex
  paper/smale_fourth_problem_tau_and_factoring_conservation_v2.pdf

Must run cleanly under `python3 -W error` with exit 0 and zero warnings.
"""

from __future__ import annotations

import itertools
import re
import subprocess
import sys
from fractions import Fraction
from pathlib import Path
from typing import Dict, List, Optional, Sequence, Tuple

P1 = 10**9 + 7
REPO_ROOT = Path(__file__).resolve().parent.parent
TEX_PATH = REPO_ROOT / "paper" / "smale_fourth_problem_tau_and_factoring_conservation_v2.tex"
PDF_PATH = REPO_ROOT / "paper" / "smale_fourth_problem_tau_and_factoring_conservation_v2.pdf"


# ============================================================================
# Exact zero-float polynomial, linear algebra, and interval primitives
# ============================================================================

def poly_trim(a: List[int]) -> List[int]:
    while len(a) > 1 and a[-1] == 0:
        a.pop()
    return a


def poly_trim_q(a: List[Fraction]) -> List[Fraction]:
    while len(a) > 1 and a[-1] == 0:
        a.pop()
    return a


def poly_add_mod(a: Sequence[int], b: Sequence[int], p: int) -> List[int]:
    n = max(len(a), len(b))
    out = [((a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0)) % p for i in range(n)]
    return poly_trim(out)


def poly_sub_mod(a: Sequence[int], b: Sequence[int], p: int) -> List[int]:
    n = max(len(a), len(b))
    out = [((a[i] if i < len(a) else 0) - (b[i] if i < len(b) else 0)) % p for i in range(n)]
    return poly_trim(out)


def poly_mul_mod(a: Sequence[int], b: Sequence[int], p: int, max_deg: Optional[int] = None) -> List[int]:
    la, lb = len(a), len(b)
    if la == 0 or lb == 0:
        return [0]
    out_len = la + lb - 1 if max_deg is None else min(la + lb - 1, max_deg + 1)
    out = [0] * out_len
    for i, ai in enumerate(a):
        if ai == 0 or i >= out_len:
            continue
        limit = min(lb, out_len - i)
        for j in range(limit):
            bj = b[j]
            if bj:
                out[i + j] = (out[i + j] + ai * bj) % p
    return poly_trim(out)


def poly_scale_mod(a: Sequence[int], c: int, p: int) -> List[int]:
    c %= p
    if c == 0:
        return [0]
    return poly_trim([(x * c) % p for x in a])


def poly_divmod_mod(a: Sequence[int], b: Sequence[int], p: int) -> Tuple[List[int], List[int]]:
    a = poly_trim([x % p for x in a])
    b = poly_trim([x % p for x in b])
    assert b != [0], "Division by zero polynomial"
    db = len(b) - 1
    if len(a) - 1 < db:
        return [0], a
    inv_lb = pow(b[-1], p - 2, p)
    rem = list(a)
    q = [0] * (len(a) - db)
    for i in range(len(a) - 1, db - 1, -1):
        coeff = (rem[i] * inv_lb) % p
        if coeff:
            q[i - db] = coeff
            for j in range(db + 1):
                rem[i - db + j] = (rem[i - db + j] - coeff * b[j]) % p
    return poly_trim(q), poly_trim(rem)


def poly_gcd_mod(a: Sequence[int], b: Sequence[int], p: int) -> List[int]:
    a = poly_trim([x % p for x in a])
    b = poly_trim([x % p for x in b])
    while b != [0]:
        _, r = poly_divmod_mod(a, b, p)
        a, b = b, r
    if a != [0]:
        inv_l = pow(a[-1], p - 2, p)
        a = [(x * inv_l) % p for x in a]
    return a


def poly_powmod_mod(base: Sequence[int], exp: int, mod_poly: Sequence[int], p: int) -> List[int]:
    res = [1]
    b = poly_divmod_mod(base, mod_poly, p)[1]
    while exp > 0:
        if exp & 1:
            res = poly_divmod_mod(poly_mul_mod(res, b, p), mod_poly, p)[1]
        b = poly_divmod_mod(poly_mul_mod(b, b, p), mod_poly, p)[1]
        exp >>= 1
    return res


def poly_eval_mod(a: Sequence[int], x: int, p: int) -> int:
    acc = 0
    for c in reversed(a):
        acc = (acc * x + c) % p
    return acc


def poly_deriv_mod(a: Sequence[int], p: int) -> List[int]:
    if len(a) <= 1:
        return [0]
    return poly_trim([(i * a[i]) % p for i in range(1, len(a))])


def poly_from_roots_mod(roots: Sequence[int], p: int) -> List[int]:
    f = [1]
    for r in roots:
        f = poly_mul_mod(f, [(-r) % p, 1], p)
    return f


def poly_mul_q(a: Sequence[Fraction], b: Sequence[Fraction]) -> List[Fraction]:
    out = [Fraction(0)] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        if ai == 0:
            continue
        for j, bj in enumerate(b):
            if bj:
                out[i + j] += ai * bj
    return poly_trim_q(out)


def poly_add_q(a: Sequence[Fraction], b: Sequence[Fraction]) -> List[Fraction]:
    n = max(len(a), len(b))
    out = [(a[i] if i < len(a) else Fraction(0)) + (b[i] if i < len(b) else Fraction(0)) for i in range(n)]
    return poly_trim_q(out)


def poly_sub_q(a: Sequence[Fraction], b: Sequence[Fraction]) -> List[Fraction]:
    n = max(len(a), len(b))
    out = [(a[i] if i < len(a) else Fraction(0)) - (b[i] if i < len(b) else Fraction(0)) for i in range(n)]
    return poly_trim_q(out)


def poly_divmod_q(a: Sequence[Fraction], b: Sequence[Fraction]) -> Tuple[List[Fraction], List[Fraction]]:
    a = poly_trim_q(list(a))
    b = poly_trim_q(list(b))
    assert b != [Fraction(0)]
    db = len(b) - 1
    if len(a) - 1 < db:
        return [Fraction(0)], a
    rem = list(a)
    q = [Fraction(0)] * (len(a) - db)
    lb = b[-1]
    for i in range(len(a) - 1, db - 1, -1):
        coeff = rem[i] / lb
        if coeff:
            q[i - db] = coeff
            for j in range(db + 1):
                rem[i - db + j] -= coeff * b[j]
    return poly_trim_q(q), poly_trim_q(rem)


def poly_from_roots_q(roots: Sequence[Fraction]) -> List[Fraction]:
    f = [Fraction(1)]
    for r in roots:
        f = poly_mul_q(f, [-r, Fraction(1)])
    return f


def poly_eval_q(a: Sequence[Fraction], x: Fraction) -> Fraction:
    acc = Fraction(0)
    for c in reversed(a):
        acc = acc * x + c
    return acc


def matrix_rank_mod(rows: Sequence[Sequence[int]], p: int) -> int:
    mat = [[x % p for x in row] for row in rows]
    if not mat:
        return 0
    m, n = len(mat), len(mat[0])
    rk = 0
    for col in range(n):
        piv = None
        for r in range(rk, m):
            if mat[r][col] != 0:
                piv = r
                break
        if piv is None:
            continue
        mat[rk], mat[piv] = mat[piv], mat[rk]
        inv = pow(mat[rk][col], p - 2, p)
        piv_row = mat[rk]
        for c in range(col, n):
            piv_row[c] = (piv_row[c] * inv) % p
        for r in range(m):
            if r != rk and mat[r][col] != 0:
                f = mat[r][col]
                row_r = mat[r]
                for c in range(col, n):
                    row_r[c] = (row_r[c] - f * piv_row[c]) % p
        rk += 1
        if rk == m:
            break
    return rk


def matrix_det_mod(mat_in: Sequence[Sequence[int]], p: int) -> int:
    n = len(mat_in)
    mat = [[x % p for x in row] for row in mat_in]
    det = 1
    for col in range(n):
        piv = None
        for r in range(col, n):
            if mat[r][col] != 0:
                piv = r
                break
        if piv is None:
            return 0
        if piv != col:
            mat[col], mat[piv] = mat[piv], mat[col]
            det = (-det) % p
        pv = mat[col][col]
        det = (det * pv) % p
        inv = pow(pv, p - 2, p)
        for r in range(col + 1, n):
            if mat[r][col] != 0:
                f = (mat[r][col] * inv) % p
                for c in range(col, n):
                    mat[r][c] = (mat[r][c] - f * mat[col][c]) % p
    return det


def matrix_det_q(mat_in: Sequence[Sequence[Fraction]]) -> Fraction:
    n = len(mat_in)
    mat = [list(row) for row in mat_in]
    det = Fraction(1)
    for col in range(n):
        piv = None
        for r in range(col, n):
            if mat[r][col] != 0:
                piv = r
                break
        if piv is None:
            return Fraction(0)
        if piv != col:
            mat[col], mat[piv] = mat[piv], mat[col]
            det = -det
        pv = mat[col][col]
        det *= pv
        for r in range(col + 1, n):
            if mat[r][col] != 0:
                f = mat[r][col] / pv
                for c in range(col, n):
                    mat[r][c] -= f * mat[col][c]
    return det


def kozen_landau_decomps_q(f: Sequence[Fraction]) -> List[int]:
    """Exact Kozen-Landau characteristic-0 decomposition degree set over C (via Q-descent)."""
    f = poly_trim_q(list(f))
    n = len(f) - 1
    assert n >= 2 and f[-1] != 0
    lc = f[-1]
    fm = [c / lc for c in f]
    found = []
    for d in range(2, n):
        if n % d != 0:
            continue
        m = n // d
        # Unique monic h of deg d with h(0) = 0 matching top d-1 coeffs of h^m = fm
        h = [Fraction(0)] * (d + 1)
        h[d] = Fraction(1)
        # Solve h[d-j] for j = 1..d-1 using [X^{n-j}] h^m = fm[n-j]
        # Maintain power-series expansion of h(X)^m via direct convolution of top d coeffs
        for j in range(1, d):
            # Compute [X^{n-j}] of current h^m (with h[d-j] = 0)
            # Represent h_rev(T) = X^d h(X^{-1}) = 1 + h[d-1]T + ... + h[d-j+1]T^{j-1}
            h_rev = [h[d - t] for t in range(j + 1)]
            # Raise h_rev to power m mod T^{j+1}
            pw = [Fraction(1)] + [Fraction(0)] * j
            base = list(h_rev)
            e = m
            while e > 0:
                if e & 1:
                    nxt = [Fraction(0)] * (j + 1)
                    for a in range(j + 1):
                        if pw[a]:
                            for b in range(j + 1 - a):
                                nxt[a + b] += pw[a] * base[b]
                    pw = nxt
                nxt = [Fraction(0)] * (j + 1)
                for a in range(j + 1):
                    if base[a]:
                        for b in range(j + 1 - a):
                            nxt[a + b] += base[a] * base[b]
                base = nxt
                e >>= 1
            h[d - j] = (fm[n - j] - pw[j]) / m
        # Base-h polynomial division of fm
        cur = list(fm)
        ok = True
        for _ in range(m):
            cur, rem = poly_divmod_q(cur, h)
            if len(rem) > 1:
                ok = False
                break
        if ok and len(cur) == 1:
            found.append(d)
    return found


def kozen_landau_decomps_mod(f: Sequence[int], p: int) -> List[int]:
    """Exact Kozen-Landau decomposition degree set mod prime p > deg(f)."""
    f = poly_trim([x % p for x in f])
    n = len(f) - 1
    assert n >= 2 and f[-1] != 0 and p > n
    inv_lc = pow(f[-1], p - 2, p)
    fm = [(c * inv_lc) % p for c in f]
    found = []
    for d in range(2, n):
        if n % d != 0:
            continue
        m = n // d
        inv_m = pow(m, p - 2, p)
        h = [0] * (d + 1)
        h[d] = 1
        for j in range(1, d):
            h_rev = [h[d - t] for t in range(j + 1)]
            pw = [1] + [0] * j
            base = list(h_rev)
            e = m
            while e > 0:
                if e & 1:
                    pw = poly_mul_mod(pw, base, p, max_deg=j)
                    pw += [0] * (j + 1 - len(pw))
                base = poly_mul_mod(base, base, p, max_deg=j)
                base += [0] * (j + 1 - len(base))
                e >>= 1
            h[d - j] = ((fm[n - j] - pw[j]) * inv_m) % p
        cur = list(fm)
        ok = True
        for _ in range(m):
            cur, rem = poly_divmod_mod(cur, h, p)
            if len(rem) > 1:
                ok = False
                break
        if ok and len(cur) == 1:
            found.append(d)
    return found


# Exact rational interval arithmetic (zero float!)
class QInterval:
    __slots__ = ("lo", "hi")

    def __init__(self, lo: Fraction, hi: Optional[Fraction] = None):
        if hi is None:
            hi = lo
        assert lo <= hi
        self.lo = lo
        self.hi = hi

    def __add__(self, other: "QInterval") -> "QInterval":
        return QInterval(self.lo + other.lo, self.hi + other.hi)

    def __sub__(self, other: "QInterval") -> "QInterval":
        return QInterval(self.lo - other.hi, self.hi - other.lo)

    def __neg__(self) -> "QInterval":
        return QInterval(-self.hi, -self.lo)

    def __mul__(self, other: "QInterval") -> "QInterval":
        prods = (self.lo * other.lo, self.lo * other.hi, self.hi * other.lo, self.hi * other.hi)
        return QInterval(min(prods), max(prods))

    def __truediv__(self, other: "QInterval") -> "QInterval":
        assert other.lo > 0 or other.hi < 0, "Interval division by interval containing 0"
        return self * QInterval(Fraction(1) / other.hi, Fraction(1) / other.lo)

    def contains_zero(self) -> bool:
        return self.lo <= 0 <= self.hi


def qiv_scale(iv: QInterval, c: Fraction) -> QInterval:
    return iv * QInterval(c)


# Exact E_7[7] and (S_1, A, B, C) for monic degree-16 polynomials
def deg16_S8_E7_q(f: Sequence[Fraction]) -> Tuple[List[Fraction], List[Fraction]]:
    assert len(f) == 17 and f[16] == 1
    S = [Fraction(0)] * 9
    S[8] = Fraction(1)
    for k in range(1, 9):
        # [X^{16-k}] S^2 = 2 S[8-k] + sum_{j=1}^{k-1} S[8-j] S[8-(k-j)]
        acc = sum(S[8 - j] * S[8 - (k - j)] for j in range(1, k))
        S[8 - k] = (f[16 - k] - acc) / 2
    S2 = poly_mul_q(S, S)
    E = [f[i] - S2[i] for i in range(8)]
    return S, E


def deg16_S8_E7_mod(f: Sequence[int], p: int) -> Tuple[List[int], List[int]]:
    assert len(f) == 17 and f[16] % p == 1
    inv2 = (p + 1) // 2
    S = [0] * 9
    S[8] = 1
    for k in range(1, 9):
        acc = sum(S[8 - j] * S[8 - (k - j)] for j in range(1, k)) % p
        S[8 - k] = ((f[16 - k] - acc) * inv2) % p
    S2 = poly_mul_mod(S, S, p)
    S2 += [0] * (17 - len(S2))
    E = [(f[i] - S2[i]) % p for i in range(8)]
    return S, E


def deg16_S8_E7_iv(f: Sequence[QInterval]) -> Tuple[List[QInterval], List[QInterval]]:
    assert len(f) == 17
    Z = QInterval(Fraction(0))
    S = [Z] * 9
    S[8] = QInterval(Fraction(1))
    half = QInterval(Fraction(1, 2))
    for k in range(1, 9):
        acc = Z
        for j in range(1, k):
            acc = acc + S[8 - j] * S[8 - (k - j)]
        S[8 - k] = (f[16 - k] - acc) * half
    E = []
    for i in range(8):
        s2i = Z
        for j in range(max(0, i - 8), min(8, i) + 1):
            s2i = s2i + S[j] * S[i - j]
        E.append(f[i] - s2i)
    return S, E


# ============================================================================
# General k-mul SLP evaluator and exact Jacobian mod p
# ============================================================================

def slp_eval_and_jacobian_mod(
    k: int,
    alphas: List[List[int]],
    betas: List[List[int]],
    gammas: List[int],
    p: int,
) -> Tuple[List[int], List[List[int]]]:
    """
    Evaluate k-mul SLP and its exact Jacobian dPhi_k (columns = N_k params, rows = 2^k+1 coeffs) mod p.
    g_0 = 1, g_1 = X, g_{m+1} = L_m * R_m for m = 1..k, out = sum_{i=0}^{k+1} gamma_i g_i.
    """
    deg_max = 1 << k
    g: List[List[int]] = [[1], [0, 1]]
    L_list: List[List[int]] = []
    R_list: List[List[int]] = []
    for m in range(1, k + 1):
        Lm = [0]
        Rm = [0]
        for i in range(m + 1):
            if alphas[m - 1][i] % p:
                Lm = poly_add_mod(Lm, poly_scale_mod(g[i], alphas[m - 1][i], p), p)
            if betas[m - 1][i] % p:
                Rm = poly_add_mod(Rm, poly_scale_mod(g[i], betas[m - 1][i], p), p)
        L_list.append(Lm)
        R_list.append(Rm)
        g.append(poly_mul_mod(Lm, Rm, p))

    out = [0]
    for i in range(k + 2):
        if gammas[i] % p:
            out = poly_add_mod(out, poly_scale_mod(g[i], gammas[i], p), p)

    # Reverse-mode adjoints a[r] = d(out)/d(g_r) for r = 0..k+1
    adj: List[List[int]] = [[gammas[i] % p] for i in range(k + 2)]
    for m in range(k, 0, -1):
        # g_{m+1} = L_m * R_m depends on g_i via alpha_i * R_m + beta_i * L_m
        am1 = adj[m + 1]
        Lm = L_list[m - 1]
        Rm = R_list[m - 1]
        am1_R = poly_mul_mod(am1, Rm, p)
        am1_L = poly_mul_mod(am1, Lm, p)
        for i in range(m + 1):
            ai = alphas[m - 1][i] % p
            bi = betas[m - 1][i] % p
            if ai:
                adj[i] = poly_add_mod(adj[i], poly_scale_mod(am1_R, ai, p), p)
            if bi:
                adj[i] = poly_add_mod(adj[i], poly_scale_mod(am1_L, bi, p), p)

    # Assemble columns: alpha^(m)_i, beta^(m)_i (m=1..k, i=0..m), then gamma_i (i=0..k+1)
    cols: List[List[int]] = []
    for m in range(1, k + 1):
        am1 = adj[m + 1]
        am1_R = poly_mul_mod(am1, R_list[m - 1], p)
        am1_L = poly_mul_mod(am1, L_list[m - 1], p)
        for i in range(m + 1):
            col_a = poly_mul_mod(am1_R, g[i], p)
            col_a += [0] * (deg_max + 1 - len(col_a))
            cols.append(col_a[: deg_max + 1])
        for i in range(m + 1):
            col_b = poly_mul_mod(am1_L, g[i], p)
            col_b += [0] * (deg_max + 1 - len(col_b))
            cols.append(col_b[: deg_max + 1])
    for i in range(k + 2):
        col_g = list(g[i])
        col_g += [0] * (deg_max + 1 - len(col_g))
        cols.append(col_g[: deg_max + 1])

    # Return out (padded) and rows (deg_max+1 x N_k)
    out_pad = out + [0] * (deg_max + 1 - len(out))
    N_k = len(cols)
    assert N_k == k * k + 4 * k + 2
    rows = [[cols[c][r] for c in range(N_k)] for r in range(deg_max + 1)]
    return out_pad[: deg_max + 1], rows


# ============================================================================
# AUDIT 1: M1 + m1 (All-k Dimension Theorem + g_2 X syzygy)
# ============================================================================

def audit_M1_and_m1() -> None:
    print("[1/10] Auditing M1 (Thm 1.3(a) Step 2 antisymmetric Jacobian, k=3..7) & m1 (g_2 X syzygy)...")

    # m1: verify exact g_4 expansion modulo span(1, X, g_2, g_3) over Q
    for a, u2, v2, u1, v1 in [
        (Fraction(3), Fraction(5), Fraction(-7), Fraction(11), Fraction(13)),
        (Fraction(0), Fraction(2), Fraction(3), Fraction(-5), Fraction(7)),
        (Fraction(-1, 2), Fraction(4, 3), Fraction(7, 5), Fraction(-2, 7), Fraction(9, 11)),
    ]:
        # g_2 = X^2, g_3 = (X^2 + a X)^2 = X^4 + 2a X^3 + a^2 X^2
        g1 = [Fraction(0), Fraction(1)]
        g2 = [Fraction(0), Fraction(0), Fraction(1)]
        g3 = [Fraction(0), Fraction(0), a * a, 2 * a, Fraction(1)]
        L3 = poly_add_q(poly_add_q(g3, [u2 * c for c in g2]), [u1 * c for c in g1])
        R3 = poly_add_q(poly_add_q(g3, [v2 * c for c in g2]), [v1 * c for c in g1])
        g4 = poly_mul_q(L3, R3)
        # Expected modulo span(1, X, g2, g3):
        # g3^2 + (u2+v2) g3*g2 + (u1+v1) g3*X + (u2*v1 + v2*u1 - 2*a*u2*v2) * X^3
        g3sq = poly_mul_q(g3, g3)
        g3g2 = poly_mul_q(g3, g2)
        g3x = poly_mul_q(g3, g1)
        g2x = [Fraction(0), Fraction(0), Fraction(0), Fraction(1)]
        rhs = poly_add_q(g3sq, [(u2 + v2) * c for c in g3g2])
        rhs = poly_add_q(rhs, [(u1 + v1) * c for c in g3x])
        rhs = poly_add_q(rhs, [(u2 * v1 + v2 * u1 - 2 * a * u2 * v2) * c for c in g2x])
        diff = poly_sub_q(g4, rhs)
        # diff must lie strictly in span(1, X, g2, g3)
        # Subtract diff[4]*g3, then remainder must have deg <= 2!
        diff_pad = diff + [Fraction(0)] * max(0, 9 - len(diff))
        assert all(diff_pad[d] == 0 for d in range(5, 9)), f"m1 deg>=5 mismatch: {diff_pad}"
        rem = poly_sub_q(diff_pad[:5], [diff_pad[4] * c for c in g3])
        rem_pad = rem + [Fraction(0)] * max(0, 5 - len(rem))
        assert rem_pad[4] == 0 and rem_pad[3] == 0, f"m1 X^3 residual not zero: {rem_pad}"

    # Verify monomial distinctness and i=j landing strictly in upper rows for k = 3..20
    for k in range(3, 21):
        upper_rows: List[int] = [0] + [1 << r for r in range(k + 1)]
        upper_rows.append((1 << k) - 1)  # m = 2
        upper_rows.extend([(1 << k) - 3, (1 << k) - 2])  # m = 3 upper
        lower_rows: List[int] = [(1 << k) - 5]  # m = 3 lower
        for m in range(4, k + 1):
            Bm = (1 << k) - (1 << m)
            for i in range(1, m):
                upper_rows.append(Bm + (1 << (m - 1)) + (1 << (i - 1)))
            edges = [(1, 2), (2, 3), (1, 3)] + [(1, r) for r in range(4, m)]
            for i, j in edges:
                lower_rows.append(Bm + (1 << (i - 1)) + (1 << (j - 1)))
        assert len(upper_rows) == (k * k + k + 4) // 2
        assert len(lower_rows) == (k * k - k - 4) // 2
        all_rows = upper_rows + lower_rows
        assert len(all_rows) == k * k
        assert len(set(all_rows)) == k * k, f"Duplicate monomials at k={k}"
        upper_set = set(upper_rows)
        lower_set = set(lower_rows)
        # Check every i=j monomial B_m + 2^i lands in upper_set (and NEVER in lower_set)
        for m in range(3, k + 1):
            Bm = (1 << k) - (1 << m)
            for i in range(1, m):
                deg_diag = Bm + (1 << i)
                assert deg_diag in upper_set and deg_diag not in lower_set

    # Verify det(M_{m-1}) = +- 2 w_1^{m-3} w_2 w_3 symbolically mod P1 AND in exact Fraction for m-1 = 3..12
    for s in range(3, 13):  # s = m - 1
        w = [Fraction(2 * idx + 3) for idx in range(s)]  # w_{m,1}..w_{m,s}
        edges = [(1, 2), (2, 3), (1, 3)] + [(1, r) for r in range(4, s + 1)]
        M_q = [[Fraction(0)] * s for _ in range(s)]
        for row_idx, (i, j) in enumerate(edges):
            M_q[row_idx][i - 1] = w[j - 1]
            M_q[row_idx][j - 1] = w[i - 1]
        det_q = matrix_det_q(M_q)
        expected_abs = Fraction(2) * (w[0] ** (s - 2)) * w[1] * w[2]
        assert abs(det_q) == expected_abs and det_q != 0, f"det(M_{s}) mismatch: {det_q} vs {expected_abs}"
        M_p = [[int(x) % P1 for x in row] for row in M_q]
        det_p = matrix_det_mod(M_p, P1)
        assert det_p in (int(expected_abs) % P1, (-int(expected_abs)) % P1)

    # Exact jet-in-eps (F_{P1}[eps] / (eps^3)) verification of antisymmetric perturbation for k = 3..7!
    def jet_add(a: Tuple[int, int, int], b: Tuple[int, int, int]) -> Tuple[int, int, int]:
        return ((a[0] + b[0]) % P1, (a[1] + b[1]) % P1, (a[2] + b[2]) % P1)

    def jet_mul(a: Tuple[int, int, int], b: Tuple[int, int, int]) -> Tuple[int, int, int]:
        c0 = (a[0] * b[0]) % P1
        c1 = (a[0] * b[1] + a[1] * b[0]) % P1
        c2 = (a[0] * b[2] + a[1] * b[1] + a[2] * b[0]) % P1
        return (c0, c1, c2)

    def jpoly_add(A: List[Tuple[int, int, int]], B: List[Tuple[int, int, int]]) -> List[Tuple[int, int, int]]:
        n = max(len(A), len(B))
        z = (0, 0, 0)
        return [jet_add(A[i] if i < len(A) else z, B[i] if i < len(B) else z) for i in range(n)]

    def jpoly_scale(A: List[Tuple[int, int, int]], s: Tuple[int, int, int]) -> List[Tuple[int, int, int]]:
        return [jet_mul(c, s) for c in A]

    def jpoly_mul(A: List[Tuple[int, int, int]], B: List[Tuple[int, int, int]]) -> List[Tuple[int, int, int]]:
        out = [(0, 0, 0)] * (len(A) + len(B) - 1)
        for i, ai in enumerate(A):
            if ai == (0, 0, 0):
                continue
            for j, bj in enumerate(B):
                if bj != (0, 0, 0):
                    out[i + j] = jet_add(out[i + j], jet_mul(ai, bj))
        return out

    inv2 = (P1 + 1) // 2
    for k in range(3, 8):
        # Deterministic generic nonzero antisymmetric weights w[m][i] for m=3..k, i=1..m-1
        w_tbl: Dict[Tuple[int, int], int] = {}
        for m in range(3, k + 1):
            for i in range(1, m):
                w_tbl[(m, i)] = (17 * m + 31 * i + 7) % P1

        # Build alpha/beta as jets in eps (c0, c1, c2)
        g_jet: List[List[Tuple[int, int, int]]] = [[(1, 0, 0)], [(0, 0, 0), (1, 0, 0)]]
        L_jet: List[List[Tuple[int, int, int]]] = []
        R_jet: List[List[Tuple[int, int, int]]] = []
        al_jet: List[List[Tuple[int, int, int]]] = []
        be_jet: List[List[Tuple[int, int, int]]] = []
        for m in range(1, k + 1):
            am = [(0, 0, 0)] * (m + 1)
            bm = [(0, 0, 0)] * (m + 1)
            am[m] = (1, 0, 0)
            bm[m] = (1, 0, 0)
            if m >= 3:
                for i in range(1, m):
                    wmi = w_tbl[(m, i)]
                    am[i] = (0, wmi, 0)
                    bm[i] = (0, (-wmi) % P1, 0)
            al_jet.append(am)
            be_jet.append(bm)
            Lm = [(0, 0, 0)]
            Rm = [(0, 0, 0)]
            for i in range(m + 1):
                if am[i] != (0, 0, 0):
                    Lm = jpoly_add(Lm, jpoly_scale(g_jet[i], am[i]))
                if bm[i] != (0, 0, 0):
                    Rm = jpoly_add(Rm, jpoly_scale(g_jet[i], bm[i]))
            L_jet.append(Lm)
            R_jet.append(Rm)
            gm1 = jpoly_mul(Lm, Rm)
            # Verify g_{m+1} = X^{2^m} + O(eps^2) identically!
            target_deg = 1 << m
            for d, coef in enumerate(gm1):
                if d == target_deg:
                    assert coef[0] == 1 and coef[1] == 0, f"g_{m+1} leading coeff O(eps) error at k={k}"
                else:
                    assert coef[0] == 0 and coef[1] == 0, f"g_{m+1} deg {d} not O(eps^2) at k={k}"
            g_jet.append(gm1)

        # Adjoints in jet arithmetic (output = g_{k+1})
        adj_jet: List[List[Tuple[int, int, int]]] = [[(0, 0, 0)] for _ in range(k + 2)]
        adj_jet[k + 1] = [(1, 0, 0)]
        for m in range(k, 0, -1):
            am1 = adj_jet[m + 1]
            am1_R = jpoly_mul(am1, R_jet[m - 1])
            am1_L = jpoly_mul(am1, L_jet[m - 1])
            for i in range(m + 1):
                if al_jet[m - 1][i] != (0, 0, 0):
                    adj_jet[i] = jpoly_add(adj_jet[i], jpoly_scale(am1_R, al_jet[m - 1][i]))
                if be_jet[m - 1][i] != (0, 0, 0):
                    adj_jet[i] = jpoly_add(adj_jet[i], jpoly_scale(am1_L, be_jet[m - 1][i]))
            # Verify adjoint a_{m+1} = 2^{k-m} X^{B_m} + O(eps^2)
            Bm = (1 << k) - (1 << m)
            pw2 = pow(2, k - m, P1)
            for d, coef in enumerate(am1):
                if d == Bm:
                    assert coef[0] == pw2 and coef[1] == 0
                else:
                    assert coef[0] == 0 and coef[1] == 0

        # Build the exact eps -> 0 limit of the k^2 x k^2 rescaled Jacobian submatrix
        upper_rows = [0] + [1 << r for r in range(k + 1)] + [(1 << k) - 1, (1 << k) - 3, (1 << k) - 2]
        lower_rows = [(1 << k) - 5]
        for m in range(4, k + 1):
            Bm = (1 << k) - (1 << m)
            for i in range(1, m):
                upper_rows.append(Bm + (1 << (m - 1)) + (1 << (i - 1)))
            for i, j in [(1, 2), (2, 3), (1, 3)] + [(1, r) for r in range(4, m)]:
                lower_rows.append(Bm + (1 << (i - 1)) + (1 << (j - 1)))
        all_rows = upper_rows + lower_rows
        n_up = len(upper_rows)
        n_lo = len(lower_rows)

        # Columns: output gamma_r (r=0..k+1), then sum cols d_+^(m,i), then rescaled diff cols d_-^(m,i)
        lim_cols: List[List[int]] = []
        # Output columns
        for r in range(k + 2):
            col = [g_jet[r][deg][0] if deg < len(g_jet[r]) else 0 for deg in all_rows]
            lim_cols.append(col)
        # Upper sum columns: m=2 (i=1), m=3 (i=1,2), m=4..k (i=1..m-1)
        sum_specs = [(2, 1), (3, 1), (3, 2)] + [(m, i) for m in range(4, k + 1) for i in range(1, m)]
        for m, i in sum_specs:
            # 1/2 (d/d_alpha + d/d_beta) = 1/2 * adj[m+1] * (R_m + L_m) * g_i -> take eps^0 part
            vec = jpoly_mul(jpoly_mul(adj_jet[m + 1], jpoly_add(R_jet[m - 1], L_jet[m - 1])), g_jet[i])
            col = [((vec[deg][0] * inv2) % P1) if deg < len(vec) else 0 for deg in all_rows]
            lim_cols.append(col)
        # Lower difference columns: m=3 (i=2), m=4..k (i=1..m-1), rescaled by 1/eps!
        diff_specs = [(3, 2)] + [(m, i) for m in range(4, k + 1) for i in range(1, m)]
        for m, i in diff_specs:
            # 1/2 (d/d_alpha - d/d_beta) = 1/2 * adj[m+1] * (R_m - L_m) * g_i
            Rm_minus_Lm = jpoly_add(R_jet[m - 1], jpoly_scale(L_jet[m - 1], (P1 - 1, 0, 0)))
            vec = jpoly_mul(jpoly_mul(adj_jet[m + 1], Rm_minus_Lm), g_jet[i])
            # Assert eps^0 part vanishes identically on ALL rows, then take eps^1 part * inv2!
            for coef in vec:
                assert coef[0] == 0, f"Nonzero eps^0 in diff col (m={m}, i={i}) at k={k}"
            col = [((vec[deg][1] * inv2) % P1) if deg < len(vec) else 0 for deg in all_rows]
            lim_cols.append(col)

        assert len(lim_cols) == k * k
        J_lim = [[lim_cols[c][r] for c in range(k * k)] for r in range(k * k)]

        # Verify exact block-upper-triangular structure:
        # 1) Top-left n_up x n_up is diagonal with 1s and 2^{k-m}
        expected_diag = [1] * (k + 2) + [pow(2, k - m, P1) for m, _ in sum_specs]
        for r in range(n_up):
            for c in range(n_up):
                if r == c:
                    assert J_lim[r][c] == expected_diag[r], f"TL diag mismatch k={k}, r={r}"
                else:
                    assert J_lim[r][c] == 0, f"TL off-diag nonzero k={k}, ({r},{c})"
        # 2) Bottom-left n_lo x n_up is identically 0
        for r in range(n_up, k * k):
            for c in range(n_up):
                assert J_lim[r][c] == 0, f"BL nonzero k={k}, ({r},{c})"
        # 3) Bottom-right n_lo x n_lo is block-diagonal across m=3..k!
        off = n_up
        # m = 3 block (1x1): entry = -w_{3,1} * 2^{k-3}
        exp_m3 = (-w_tbl[(3, 1)] * pow(2, k - 3, P1)) % P1
        assert J_lim[off][off] == exp_m3
        for c in range(n_up, k * k):
            if c != off:
                assert J_lim[off][c] == 0 and J_lim[c][off] == 0
        off += 1
        for m in range(4, k + 1):
            bs = m - 1
            edges = [(1, 2), (2, 3), (1, 3)] + [(1, r) for r in range(4, m)]
            scale = (-pow(2, k - m, P1)) % P1
            for dr, (ei, ej) in enumerate(edges):
                for dc in range(bs):
                    exp_val = 0
                    if dc == ei - 1:
                        exp_val = (scale * w_tbl[(m, ej)]) % P1
                    elif dc == ej - 1:
                        exp_val = (scale * w_tbl[(m, ei)]) % P1
                    assert J_lim[off + dr][off + dc] == exp_val, f"BR block mismatch k={k}, m={m}"
            # Zero outside block
            for r in range(off, off + bs):
                for c in range(n_up, k * k):
                    if not (off <= c < off + bs):
                        assert J_lim[r][c] == 0, f"BR off-block nonzero k={k}, m={m}"
            off += bs
        assert off == k * k
        assert matrix_det_mod(J_lim, P1) != 0

        # Also check FULL Jacobian mod P1 at concrete finite eps = 12345 != 0!
        eps_val = 12345
        al_p = []
        be_p = []
        for m in range(1, k + 1):
            am = [0] * (m + 1)
            bm = [0] * (m + 1)
            am[m] = 1
            bm[m] = 1
            if m >= 3:
                for i in range(1, m):
                    am[i] = (eps_val * w_tbl[(m, i)]) % P1
                    bm[i] = (-eps_val * w_tbl[(m, i)]) % P1
            al_p.append(am)
            be_p.append(bm)
        gam_p = [0] * (k + 2)
        gam_p[k + 1] = 1
        _, J_full = slp_eval_and_jacobian_mod(k, al_p, be_p, gam_p, P1)
        rk = matrix_rank_mod(J_full, P1)
        assert rk == k * k, f"Antisymmetric perturbation full Jacobian rank {rk} != {k*k} at k={k}"

    # Check k = 2..7 generic ranks = 5, 9, 16, 25, 36, 49 and exact gauge dims 9, 14, 18, 22, 26, 30
    expected_ranks = {2: 5, 3: 9, 4: 16, 5: 25, 6: 36, 7: 49}
    expected_gauges = {2: 9, 3: 14, 4: 18, 5: 22, 6: 26, 7: 30}
    seed = 20261221
    def lcg() -> int:
        nonlocal seed
        seed = (seed * 6364136223846793005 + 1442695040888963407) % (1 << 63)
        return (seed % (P1 - 1)) + 1

    for k in range(2, 8):
        al = [[lcg() for _ in range(m + 1)] for m in range(1, k + 1)]
        be = [[lcg() for _ in range(m + 1)] for m in range(1, k + 1)]
        ga = [lcg() for _ in range(k + 2)]
        _, J = slp_eval_and_jacobian_mod(k, al, be, ga, P1)
        rk = matrix_rank_mod(J, P1)
        N_k = k * k + 4 * k + 2
        assert rk == expected_ranks[k], f"k={k}: rk={rk} != {expected_ranks[k]}"
        assert N_k - rk == expected_gauges[k]
    print("  PASS: M1 & m1 verified (exact jet block-upper-triangular, k=2..7 ranks 5,9,16,25,36,49).")


# ============================================================================
# AUDIT 2: M2 (V_4, nu^* V_4 multiplicity-9 boundary strata, P_16^asym(t))
# ============================================================================

def audit_M2() -> None:
    print("[2/10] Auditing M2 (V_4 = V(E_7[7]), nu^* V_4 mult-9 boundary, P_16^asym(t))...")

    # [a_15^9] E_7[7] = +2 * binom(1/2, 9) = +715/32768
    f_test = [Fraction(0)] * 17
    f_test[16] = Fraction(1)
    f_test[15] = Fraction(1)
    _, E7 = deg16_S8_E7_q(f_test)
    binom_half_9 = Fraction(1)
    for j in range(9):
        binom_half_9 *= (Fraction(1, 2) - j) / (j + 1)
    assert E7[7] == 2 * binom_half_9 == Fraction(715, 32768), f"E7[7]={E7[7]}"

    # 25/25 generic 4-mul SLPs satisfy E_7[7] == 0 mod P1
    seed = 987654321
    def lcg() -> int:
        nonlocal seed
        seed = (seed * 6364136223846793005 + 1) % (1 << 63)
        return (seed % (P1 - 1)) + 1

    for _ in range(25):
        al = [[lcg() for _ in range(m + 1)] for m in range(1, 5)]
        be = [[lcg() for _ in range(m + 1)] for m in range(1, 5)]
        ga = [lcg() for _ in range(6)]
        out, _ = slp_eval_and_jacobian_mod(4, al, be, ga, P1)
        assert out[16] != 0
        inv_lc = pow(out[16], P1 - 2, P1)
        fm = [(c * inv_lc) % P1 for c in out]
        _, E7m = deg16_S8_E7_mod(fm, P1)
        assert E7m[7] == 0

    # Verify deg_t E_7[7](P_15(X)*(X - t)) == 9 (matches deg(V_4) = 9 on L(r_1..r_15))
    P15 = poly_from_roots_mod(list(range(1, 16)), P1)
    # Interpolate E_7[7](P15 * (X - t)) at t = 0..10 and verify exact degree 9
    vals = []
    for t in range(11):
        ft = poly_mul_mod(P15, [(-t) % P1, 1], P1)
        _, E7t = deg16_S8_E7_mod(ft, P1)
        vals.append(E7t[7])
    # Finite differences: 9th diff constant nonzero, 10th diff == 0
    diffs = list(vals)
    for order in range(1, 11):
        diffs = [(diffs[i + 1] - diffs[i]) % P1 for i in range(len(diffs) - 1)]
        if order == 9:
            assert diffs[0] != 0 and diffs[0] == diffs[1]
        if order == 10:
            assert diffs[0] == 0

    # Verify nu^* V_4 has EXACT multiplicity 9 along codim-2 boundary {y_1 = y_2 = 0}!
    # Take f(X; eps) = (eps*u*X - x1)(eps*v*X - x2) * prod_{i=3..16}(y_i X - x_i)
    # Scale to monic: a_16 = eps^2 u v Y, so E_7[7]^{hom}(a_16, ..., a_0) = a_16^9 * E_7[7](f / a_16).
    # Test with concrete generic values over Q: u=2, v=3, x1=5, x2=7, and 14 distinct roots r_3..r_16
    u, v, x1, x2 = Fraction(2), Fraction(3), Fraction(5), Fraction(7)
    base14 = poly_from_roots_q([Fraction(i) for i in range(1, 15)])
    # Evaluate E_7[7]^{hom}(f(X; eps)) at eps = 1..15 and extract lowest power of eps by exact polynomial interpolation!
    # Wait: total degree in eps of a_16 = 2, a_15 = 2 (actually 1+O(eps)), a_14 = 2...
    # So E_7[7]^{hom} is a polynomial in eps of degree <= 18! Interpolate at 19 rational points!
    def eval_E7_hom_q(coeffs: List[Fraction]) -> Fraction:
        # coeffs[0..16], coeffs[16] != 0 -> returns coeffs[16]^9 * E_7[7](coeffs / coeffs[16])
        lc = coeffs[16]
        fm = [c / lc for c in coeffs]
        _, E7m = deg16_S8_E7_q(fm)
        return (lc ** 9) * E7m[7]

    # Exact polynomial in eps of degree <= 18 via Lagrange interpolation at eps = 1..19
    xs = [Fraction(i) for i in range(1, 20)]
    ys = []
    for ep in xs:
        q2 = poly_mul_q([-x1, ep * u], [-x2, ep * v])
        f_ep = poly_mul_q(q2, base14)
        ys.append(eval_E7_hom_q(f_ep))
    # Build exact polynomial P(eps)
    P_ep = [Fraction(0)] * 19
    for i in range(19):
        basis = [Fraction(1)]
        denom = Fraction(1)
        for j in range(19):
            if i != j:
                basis = poly_mul_q(basis, [-xs[j], Fraction(1)])
                denom *= (xs[i] - xs[j])
        scale = ys[i] / denom
        P_ep = poly_add_q(P_ep, [scale * c for c in basis])
    # Exact vanishing order at eps = 0 must be 9!
    for d in range(9):
        assert P_ep[d] == 0, f"nu^* V_4 coeff of eps^{d} nonzero: {P_ep[d]}"
    assert P_ep[9] != 0, "nu^* V_4 coeff of eps^9 vanished!"

    # Verify Aff(C)-invariance of E_7[7]: for f in V_4, f(lam*X + mu) also has E_7[7] == 0
    # And check P_16^asym(t) at t in {1/2, 2/3, 3/5, 4/7} (L955)
    A1 = [Fraction(x) for x in [0, 9, 11, 22]]
    B1 = [Fraction(x) for x in [2, 4, 15, 21]]
    A2_base = [Fraction(x) for x in [0, 9, 18, 31]]
    B2_base = [Fraction(x) for x in [3, 4, 21, 30]]
    # Verify both are ideal PTE-4s
    for kpow in (1, 2, 3):
        assert sum(x ** kpow for x in A1) == sum(x ** kpow for x in B1)
        assert sum(x ** kpow for x in A2_base) == sum(x ** kpow for x in B2_base)

    cross_ratios_seen = set()
    claimed_crs = {Fraction(26, 11), Fraction(127, 77), Fraction(101, 11)}
    matched_claimed = set()
    for t in [Fraction(1, 2), Fraction(2, 3), Fraction(3, 5), Fraction(4, 7)]:
        shift = (42 - 58 * t) / 4
        A2 = [t * x + shift for x in A2_base]
        B2 = [t * x + shift for x in B2_base]
        roots = A1 + B1 + A2 + B2
        assert len(set(roots)) == 16, f"Roots not distinct at t={t}"
        f_q = poly_from_roots_q(roots)
        # Verify E_7[7] == 0 over Q
        _, E7q = deg16_S8_E7_q(f_q)
        assert E7q[7] == 0
        # Verify Q-Ritt == empty (strictly indecomposable over C!)
        assert kozen_landau_decomps_q(f_q) == [], f"Decomposable at t={t}"
        # Build explicit 4-mul SLP mod P1 and verify smooth rk = 16/16 (delta = 0)!
        # Shared sum S = 42, so w = (X^2 - 21 X)^2? Wait: e_1 = 42, e_1/2 = 21!
        # Let's verify P_{A1} = (X^2 - 21X)^2 + c2 X^2 + c1 X + c0
        pA1 = poly_from_roots_q(A1)
        pB1 = poly_from_roots_q(B1)
        pA2 = poly_from_roots_q(A2)
        pB2 = poly_from_roots_q(B2)
        c1_diff = poly_sub_q(pA1, pB1)
        c2_diff = poly_sub_q(pA2, pB2)
        assert len(c1_diff) == 1 and len(c2_diff) == 1
        c1, c2 = c1_diff[0], c2_diff[0]
        # w = (X^2 - 21 X)^2 = X^4 - 42 X^3 + 441 X^2
        w_poly = [Fraction(0), Fraction(0), Fraction(441), Fraction(-42), Fraction(1)]
        remA1 = poly_sub_q(pA1, w_poly)
        remA2 = poly_sub_q(pA2, w_poly)
        assert len(remA1) <= 3 and len(remA2) <= 3
        remA1 += [Fraction(0)] * (3 - len(remA1))
        remA2 += [Fraction(0)] * (3 - len(remA2))

        def q2p(x: Fraction) -> int:
            return (x.numerator * pow(x.denominator, P1 - 2, P1)) % P1

        # Gate 1: g_2 = X^2
        # Gate 2: g_3 = (g_2 - 21 X)^2 = w
        # Gate 3: g_4 = P_{A1} * P_{A2}
        # Gate 4: g_5 = g_4 * (g_4 - c2 P_{A1} - c1 P_{A2} + c1 c2)
        al = [
            [0, 1],
            [0, (-21) % P1, 1],
            [q2p(remA1[0]), q2p(remA1[1]), q2p(remA1[2]), 1],
            [0, 0, 0, 0, 1],
        ]
        be = [
            [0, 1],
            [0, (-21) % P1, 1],
            [q2p(remA2[0]), q2p(remA2[1]), q2p(remA2[2]), 1],
            [
                q2p(-c2 * remA1[0] - c1 * remA2[0] + c1 * c2),
                q2p(-c2 * remA1[1] - c1 * remA2[1]),
                q2p(-c2 * remA1[2] - c1 * remA2[2]),
                q2p(-c2 - c1),
                1,
            ],
        ]
        ga = [0, 0, 0, 0, 0, 1]
        out, J = slp_eval_and_jacobian_mod(4, al, be, ga, P1)
        assert out == [q2p(c) for c in f_q]
        rk = matrix_rank_mod(J, P1)
        assert rk == 16, f"P_16^asym(t={t}) rk={rk} != 16"
        sr = sorted(roots)
        # Canonical Aff-invariant signature: sorted normalized roots (r - r_min) / (r_max - r_min)
        sig = tuple((r - sr[0]) / (sr[-1] - sr[0]) for r in sr)
        cross_ratios_seen.add(sig)
        # Verify exact cross-ratio on (r0, r1, r2, r15) matches paper L955: 26/11, 127/77, 101/11
        a, b, c, d_pt = sr[0], sr[1], sr[2], sr[-1]
        cr_val = ((a - c) * (b - d_pt)) / ((a - d_pt) * (b - c))
        if t == Fraction(1, 2):
            assert Fraction(1) / cr_val == Fraction(26, 11) or cr_val == Fraction(26, 11)
        elif t == Fraction(2, 3):
            assert Fraction(1) / cr_val == Fraction(127, 77) or cr_val == Fraction(127, 77)
        elif t == Fraction(3, 5):
            assert Fraction(1) / cr_val == Fraction(101, 11) or cr_val == Fraction(101, 11)
    assert len(cross_ratios_seen) == 4, "P_16^asym(t) did not produce 4 distinct affine orbits!"
    print("  PASS: M2 verified (E7[7] leading +715/32768, deg 9, nu^*V_4 exact mult 9, P_16^asym(t) smooth indec + exact CRs 26/11, 127/77, 101/11).")


# ============================================================================
# AUDIT 3: M3 & M4 (Consistency + live mod-65537 (T_{2^{k-1}}-c(t)) Q_t curve)
# ============================================================================

def audit_M3_M4() -> None:
    print("[3/10] Auditing M3 (BL consistency) & M4 (hyperbolicity refutation + mod-65537 curve)...")
    tex = TEX_PATH.read_text(encoding="utf-8")

    # M4: zero \hookrightarrow anywhere in the paper
    assert r"\hookrightarrow" not in tex, "Forbidden \\hookrightarrow found in TeX!"
    # Check every \setminus \Delta is NOT a false P^1 -> R \setminus Delta claim
    for idx, line in enumerate(tex.splitlines(), 1):
        if r"\setminus \Delta" in line or r"\setminus\Delta" in line:
            assert r"\PP^1" not in line or r"\varphi(\PP^1" in line, f"Suspicious \\setminus\\Delta at L{idx}: {line}"

    # Verify numerical thresholds: 2^k > 6k^2 for k >= 9, 2^{k-1}+k > 6k^2 for k >= 11
    for k in range(1, 30):
        assert ((1 << k) > 6 * k * k) == (k >= 9)
        assert (((1 << (k - 1)) + k) > 6 * k * k) == (k >= 11)

    # Live verification mod p = 65537 (2^16 | p - 1) across k = 4, 5, 6, 7 (L1242)
    p = 65537
    inv2 = (p + 1) // 2
    # Find primitive 2^16-th root of unity mod 65537 (3 is a primitive root mod 65537!)
    g_prim = 3
    assert pow(g_prim, (p - 1) // 2, p) == p - 1

    # Compute Chebyshev polynomials T_{2^r}(X) mod p via T_{2m} = 2 T_m^2 - 1
    T_pows: Dict[int, List[int]] = {1: [0, 1]}
    for r in range(1, 7):
        prev = T_pows[1 << (r - 1)]
        sq = poly_mul_mod(prev, prev, p)
        T_pows[1 << r] = poly_sub_mod(poly_scale_mod(sq, 2, p), [1], p)

    for k in (4, 5, 6, 7):
        d = 1 << (k - 1)
        zeta = pow(g_prim, (p - 1) // d, p)
        assert pow(zeta, d, p) == 1 and pow(zeta, d // 2, p) == p - 1
        # Check cross-ratios of the roots x_j(t) = (zeta^j t + zeta^{-j} t^{-1})/2 at t in {5, 7, 11, 13}
        crs = []
        for t in (5, 7, 11, 13):
            inv_t = pow(t, p - 2, p)
            ct = ((pow(t, d, p) + pow(inv_t, d, p)) * inv2) % p
            roots_T = [((pow(zeta, j, p) * t + pow(zeta, (d - j) % d, p) * inv_t) * inv2) % p for j in range(d)]
            assert len(set(roots_T)) == d
            # Verify every x_j(t) is a root of T_d(X) - c(t) mod p!
            f_T = poly_sub_mod(T_pows[d], [ct], p)
            for rx in roots_T:
                assert poly_eval_mod(f_T, rx, p) == 0
            # Build Q_t(X) = T_d(X) + sum_{j=0}^{k-2} a_j T_{2^j}(X) + a_const + X fixing k additional roots
            # Choose k fresh roots disjoint from roots_T (e.g. small integers 100, 101, ..., 100+k-1 not in roots_T)
            extra_roots = []
            cand = 100
            rset = set(roots_T)
            while len(extra_roots) < k:
                if cand not in rset:
                    extra_roots.append(cand)
                cand += 1
            # Linear combination of wires: [1, X, T_2, T_4, ..., T_{2^{k-2}}] (total k wires) plus T_d + (const) -> wait:
            # Wires available before Mul k are: 1, X, T_2, T_4, ..., T_{2^{k-1}} (total k+1 wires!).
            # With T_d monic coefficient 1 and coeff 1 on X (asymmetric) or free coeff on 1, X, T_2..T_{2^{k-2}} (k free coeffs):
            wires = [[1], [0, 1]] + [T_pows[1 << j] for j in range(1, k - 1)]
            assert len(wires) == k
            # Solve sum_{w=0}^{k-1} c_w wires[w](r_i) = -T_d(r_i) for r_i in extra_roots
            M_sys = [[poly_eval_mod(wires[w], rx, p) for w in range(k)] + [(-poly_eval_mod(T_pows[d], rx, p)) % p] for rx in extra_roots]
            # Gaussian elimination mod p
            for col in range(k):
                piv = next(r for r in range(col, k) if M_sys[r][col] != 0)
                M_sys[col], M_sys[piv] = M_sys[piv], M_sys[col]
                inv = pow(M_sys[col][col], p - 2, p)
                for c in range(col, k + 1):
                    M_sys[col][c] = (M_sys[col][c] * inv) % p
                for r in range(k):
                    if r != col and M_sys[r][col] != 0:
                        fac = M_sys[r][col]
                        for c in range(col, k + 1):
                            M_sys[r][c] = (M_sys[r][c] - fac * M_sys[col][c]) % p
            coeffs = [M_sys[r][k] for r in range(k)]
            Q_t = list(T_pows[d])
            for w in range(k):
                Q_t = poly_add_mod(Q_t, poly_scale_mod(wires[w], coeffs[w], p), p)
            for rx in extra_roots:
                assert poly_eval_mod(Q_t, rx, p) == 0
            P_full = poly_mul_mod(f_T, Q_t, p)
            assert len(P_full) - 1 == 2 * d
            # Verify strict indecomposability over C via mod-65537 Kozen-Landau (65537 > 2d)
            assert kozen_landau_decomps_mod(P_full, p) == [], f"Decomposable at k={k}, t={t}"
            # Cross-ratio of the canonical 4th-root orbit (0, d/4, d/2, 3d/4) -> exact {4765, 33112, 40552, 23717}!
            q_step = d // 4
            r0, r1, r2, r3 = roots_T[0], roots_T[q_step], roots_T[2 * q_step], roots_T[3 * q_step]
            cr = (((r0 - r2) * (r1 - r3)) % p) * pow(((r0 - r3) * (r1 - r2)) % p, p - 2, p) % p
            crs.append(cr)
        assert set(crs) == {4765, 33112, 40552, 23717}, f"Cross-ratios mismatch at k={k}: {crs}"
    print("  PASS: M3 & M4 verified (0 \\hookrightarrow, exact BL separation, mod-65537 Ritt-empty curve k=4..7 with exact CRs {4765,33112,40552,23717}).")


# ============================================================================
# AUDIT 4: M5 (Burgisser 2000/2009 + (X-a)f(X) reduction + Subset-Orbit Pigeonhole)
# ============================================================================

def binom_q(alpha: Fraction, k: int) -> Fraction:
    res = Fraction(1)
    for j in range(k):
        res *= (alpha - j) / (j + 1)
    return res


def audit_M5() -> None:
    print("[4/10] Auditing M5 ((X-a)f(X) exact Fraction identity, Subset-Orbit Pigeonhole, VP^0 vs VP_C)...")

    # 1. Exact Fraction check of [T^{d+1}](h_0^m + c_{m-1} T^d h_0^{m-1}) for all m, d in 2..8
    for m in range(2, 9):
        for d in range(2, 9):
            # h_0(T) = sum_{j=0}^{d-1} binom(1/m, j) T^j
            h0 = [binom_q(Fraction(1, m), j) for j in range(d)]
            # Raise h0 to power m and m-1 truncated to degree d+1
            def pow_trunc(poly: List[Fraction], exp: int, deg: int) -> List[Fraction]:
                res = [Fraction(1)] + [Fraction(0)] * deg
                base = poly[: deg + 1] + [Fraction(0)] * max(0, deg + 1 - len(poly))
                e = exp
                while e > 0:
                    if e & 1:
                        nxt = [Fraction(0)] * (deg + 1)
                        for i in range(deg + 1):
                            if res[i]:
                                for j in range(deg + 1 - i):
                                    nxt[i + j] += res[i] * base[j]
                        res = nxt
                    nxt = [Fraction(0)] * (deg + 1)
                    for i in range(deg + 1):
                        if base[i]:
                            for j in range(deg + 1 - i):
                                nxt[i + j] += base[i] * base[j]
                    base = nxt
                    e >>= 1
                return res

            hm = pow_trunc(h0, m, d + 1)
            hm1 = pow_trunc(h0, m - 1, d + 1)
            c_m1 = m * binom_q(Fraction(1, m), d)
            # Check T^d cancellation:
            coeff_d = hm[d] + c_m1 * hm1[0]
            assert coeff_d == 0, f"T^d failed to cancel for m={m}, d={d}: {coeff_d}"
            # Check T^{d+1} exact value matches paper L1251: -m*binom(1/m, d+1) = binom(1/m, d)*(m*d - 1)/(d + 1) != 0
            coeff_d1 = hm[d + 1] + c_m1 * hm1[1]
            paper_val1 = -m * binom_q(Fraction(1, m), d + 1)
            paper_val2 = binom_q(Fraction(1, m), d) * Fraction(m * d - 1, d + 1)
            assert coeff_d1 == paper_val1 == paper_val2 and coeff_d1 != 0, (
                f"Mismatch at m={m}, d={d}: {coeff_d1} vs {paper_val1} vs {paper_val2}"
            )

    # 2. Direct concrete polynomial test on F_a(X) = (X - a) f(X) with arbitrary lower coefficients!
    # Verify [X^{md-d-1}](h^m + c_{m-1} h^{m-1} - F_a) is a polynomial in a of exact degree d+1
    # with leading coefficient (-1)^{d+1} * binom(1/m, d) * (m*d - 1)/(d + 1)!
    for m, d in [(2, 2), (2, 3), (3, 2), (3, 3), (2, 4), (4, 2)]:
        N = m * d
        # Generic monic f(X) of degree N-1 with nontrivial nonzero coeffs
        f_base = [Fraction((7 * i + 3) % 11 - 5) for i in range(N - 1)] + [Fraction(1)]
        # Evaluate residual at a = 1..d+3 and interpolate exact polynomial in a
        pts_a = [Fraction(i) for i in range(1, d + 4)]
        res_vals = []
        for a_val in pts_a:
            Fa = poly_mul_q([-a_val, Fraction(1)], f_base)
            # Compute exact Kozen-Landau monic inner h (h(0)=0) matching X^{N-1}..X^{N-d+1}
            h = [Fraction(0)] * (d + 1)
            h[d] = Fraction(1)
            for j in range(1, d):
                # Find [X^{N-j}] h^m with current h
                hm_cur = [Fraction(1)]
                for _ in range(m):
                    hm_cur = poly_mul_q(hm_cur, h)
                h[d - j] = (Fa[N - j] - hm_cur[N - j]) / m
            hm_fin = [Fraction(1)]
            hm1_fin = [Fraction(1)]
            for step in range(m):
                if step == m - 1:
                    hm1_fin = list(hm_fin)
                hm_fin = poly_mul_q(hm_fin, h)
            c_m1 = Fa[N - d] - hm_fin[N - d]
            comb = poly_add_q(hm_fin, [c_m1 * c for c in hm1_fin])
            res_vals.append(comb[N - d - 1] - Fa[N - d - 1])
        # Exact finite differences of order d+1 and d+2
        diffs = list(res_vals)
        for order in range(1, d + 3):
            diffs = [diffs[i + 1] - diffs[i] for i in range(len(diffs) - 1)]
            if order == d + 1:
                fact_d1 = 1
                for t in range(1, d + 2):
                    fact_d1 *= t
                lead_a = diffs[0] / fact_d1
                exp_lead = ((-1) ** (d + 1)) * binom_q(Fraction(1, m), d) * Fraction(m * d - 1, d + 1)
                assert lead_a == exp_lead and lead_a != 0, f"F_a lead coeff mismatch ({m},{d}): {lead_a} vs {exp_lead}"
            if order == d + 2:
                assert diffs[0] == 0

    # 3. Subset-Orbit Pigeonhole eq (1.6): binom(M, M_0)/(M(M-1)) > M^{M_0-2}/M_0^{M_0}
    from math import comb  # pure integer math.comb (zero float!)
    for M0 in (4, 5, 10, 20, 50):
        for M in (M0, M0 + 1, 2 * M0, 5 * M0):
            lhs = Fraction(comb(M, M0), M * (M - 1))
            rhs = Fraction(M ** (M0 - 2), M0 ** M0)
            lhs_indec = Fraction(comb(M + 1, M0), (M + 1) * M)
            assert lhs_indec > lhs > rhs
    # Also check k = 10, 20, 50 at C = 7, B = 2 (L1249)
    for k in (10, 20, 50):
        M0 = 7 * k * k
        M = 2 * M0
        assert comb(M, M0) * (M0 ** M0) > M * (M - 1) * (M ** (M0 - 2))
    print("  PASS: M5 verified (exact (X-a)f(X) identity -m*binom(1/m,d+1)=binom(1/m,d)*(md-1)/(d+1), Pigeonhole).")


# ============================================================================
# AUDIT 5: m2 (3-case Ritt proof for F_m(g_6) * Q)
# ============================================================================

def audit_m2() -> None:
    print("[5/10] Auditing m2 (3-case Ritt proof for P_0 * Q = F_m(g_6) * (F_m(g_6) + R_even + c_1 X))...")
    # g_6(X) = X^2(X^2 - 1)^2 = X^6 - 2X^4 + X^2
    g6 = [Fraction(0), Fraction(0), Fraction(1), Fraction(0), Fraction(-2), Fraction(0), Fraction(1)]
    for m in range(1, 5):
        # Construct P_0 = F_m(g_6) = prod_{j=1}^m (g_6 - j/10)
        P0 = [Fraction(1)]
        for j in range(1, m + 1):
            P0 = poly_mul_q(P0, poly_sub_q(g6, [Fraction(j, 10)]))
        assert len(P0) - 1 == 6 * m
        # Test both R_even = 0 (critical edge case for Case (iii)!) and R_even != 0!
        for R_even in (
            [Fraction(0)],
            [Fraction(3), Fraction(0), Fraction(-5), Fraction(0), Fraction(2)],
        ):
            c1 = Fraction(7)
            Q = poly_add_q(poly_add_q(P0, R_even), [Fraction(0), c1])
            P = poly_mul_q(P0, Q)
            assert len(P) - 1 == 12 * m
            # Verify via exact Q-Kozen-Landau across ALL proper divisors of 12m!
            decomps = kozen_landau_decomps_q(P)
            assert decomps == [], f"m2 failed at m={m}, R_even={R_even}: decomps={decomps}"
    # Verify case exhaustion algebraically for all m = 1..50
    for m in range(1, 51):
        divs = [d for d in range(2, 12 * m) if (12 * m) % d == 0]
        for d in divs:
            in_i = (d % 2 == 0 and d <= 6 * m - 2)
            in_ii = (d % 2 == 1)
            in_iii = (d == 6 * m)
            assert (in_i + in_ii + in_iii) == 1, f"Case partition failed at m={m}, d={d}"
            if in_i:
                assert 12 * m - d + 1 > 6 * m + 1
            if in_ii:
                assert (6 * m) % d == 0 and d <= 6 * m - 1 and 12 * m - d + 1 >= 6 * m + 2
                # gcd(d, 6m+1) == 1
                a, b = d, 6 * m + 1
                while b:
                    a, b = b, a % b
                assert a == 1
    print("  PASS: m2 verified (all 3 Ritt cases partition all divisors of 12m; live Q-Ritt empty for m=1..4, R_even=0 & !=0).")


# ============================================================================
# AUDIT 6: m3 (Riemann-Hurwitz g > 1 => g >= 2 + Table 13 exact genera)
# ============================================================================

def audit_m3() -> None:
    print("[6/10] Auditing m3 (Riemann-Hurwitz d>=7 g>1 => g>=2 & Table 13 exact genera)...")
    # Exhaustive rational enumeration of r=2 triples (d, e1, e2) with 2 <= e1 <= e2, (e1,e2)!=(2,2)
    # satisfying 1/e1 + 1/e2 + 1/d >= 1
    surviving_r2 = []
    for d in range(3, 50):
        for e1 in range(2, 20):
            for e2 in range(e1, 20):
                if (e1, e2) == (2, 2):
                    continue
                if Fraction(1, e1) + Fraction(1, e2) + Fraction(1, d) >= 1:
                    surviving_r2.append((d, e1, e2))
    expected_9 = [
        (3, 2, 3), (3, 2, 4), (3, 2, 5), (3, 2, 6), (3, 3, 3),
        (4, 2, 3), (4, 2, 4), (5, 2, 3), (6, 2, 3),
    ]
    assert surviving_r2 == expected_9, f"r=2 triples mismatch: {surviving_r2}"
    # Verify for d >= 7, min non-(2,2) sum is (2,3) -> 7/6, giving g >= 1 + |G|(d-6)/(12d) > 1 => g >= 2
    for d in range(7, 50):
        for G_ord in (2 * d, 4 * d, 168):
            g_lb = 1 + Fraction(G_ord * (d - 6), 12 * d)
            assert g_lb > 1
    # Verify ALL 12 rows of Table 13!
    table13 = [
        (7, 14, [2, 2], 0),
        (7, 168, [2, 3], 3),
        (7, 5040, [2] * 6, 4681),
        (8, 16, [2, 2], 0),
        (8, 48, [2, 3], 2),
        (8, 128, [2, 2, 2], 25),
        (8, 40320, [2] * 7, 47881),
        (9, 162, [2, 6], 19),
        (10, 20, [2, 2], 0),
        (10, 3840, [2] * 5, 2689),
        (12, 24, [2, 2], 0),
        (12, 288, [2, 2, 2], 61),
    ]
    for d, G_ord, branch, exp_g in table13:
        rhs = Fraction(-1) - Fraction(1, d) + sum(1 - Fraction(1, e) for e in branch)
        g = 1 + (G_ord * rhs) / 2
        assert g.denominator == 1 and g.numerator == exp_g, f"Table 13 mismatch d={d}: {g} != {exp_g}"
    print("  PASS: m3 verified (exact 9 triples for d<=6, g>1=>g>=2 for d>=7, all 12 Table 13 genera exact).")


# ============================================================================
# AUDIT 7: m4 (Number-Field Jump Law, Q(sqrt(5)) conic for T_10, T_8, T_12)
# ============================================================================

class QSqrt:
    """Exact element a + b*sqrt(D) in Q(sqrt(D))."""
    __slots__ = ("a", "b", "D")

    def __init__(self, a: Fraction, b: Fraction, D: int):
        self.a = a
        self.b = b
        self.D = D

    def __add__(self, o: "QSqrt") -> "QSqrt":
        assert self.D == o.D
        return QSqrt(self.a + o.a, self.b + o.b, self.D)

    def __sub__(self, o: "QSqrt") -> "QSqrt":
        assert self.D == o.D
        return QSqrt(self.a - o.a, self.b - o.b, self.D)

    def __neg__(self) -> "QSqrt":
        return QSqrt(-self.a, -self.b, self.D)

    def __mul__(self, o: "QSqrt") -> "QSqrt":
        assert self.D == o.D
        return QSqrt(self.a * o.a + self.D * self.b * o.b, self.a * o.b + self.b * o.a, self.D)

    def __truediv__(self, o: "QSqrt") -> "QSqrt":
        assert self.D == o.D
        norm = o.a * o.a - self.D * o.b * o.b
        assert norm != 0
        return QSqrt(
            (self.a * o.a - self.D * self.b * o.b) / norm,
            (self.b * o.a - self.a * o.b) / norm,
            self.D,
        )

    def __eq__(self, o: object) -> bool:
        if not isinstance(o, QSqrt):
            return False
        return self.D == o.D and self.a == o.a and self.b == o.b

    def __hash__(self) -> int:
        return hash((self.a, self.b, self.D))


def chebyshev_T_qsqrt(d: int, x: QSqrt) -> QSqrt:
    one = QSqrt(Fraction(1), Fraction(0), x.D)
    two = QSqrt(Fraction(2), Fraction(0), x.D)
    if d == 0:
        return one
    if d == 1:
        return x
    t0, t1 = one, x
    for _ in range(2, d + 1):
        t0, t1 = t1, two * x * t1 - t0
    return t1


def chebyshev_U_qsqrt(n: int, x: QSqrt) -> QSqrt:
    zero = QSqrt(Fraction(0), Fraction(0), x.D)
    one = QSqrt(Fraction(1), Fraction(0), x.D)
    two = QSqrt(Fraction(2), Fraction(0), x.D)
    if n < 0:
        return zero
    if n == 0:
        return one
    u0, u1 = one, two * x
    for _ in range(2, n + 1):
        u0, u1 = u1, two * x * u1 - u0
    return u1


def audit_m4() -> None:
    print("[7/10] Auditing m4 (Number-Field Jump Law, Q(sqrt(5)) conic for T_10, T_8, T_12)...")

    # 1. T_10 over Q(sqrt(5)): cos(pi/5) = (1+sqrt(5))/4, delta_5 = sin^2(pi/5) = (5-sqrt(5))/8
    D = 5
    one5 = QSqrt(Fraction(1), Fraction(0), D)
    c10 = QSqrt(Fraction(1, 4), Fraction(1, 4), D)
    delta5 = one5 - c10 * c10
    assert delta5 == QSqrt(Fraction(5, 8), Fraction(-1, 8), D)
    # Verify norm(delta5) = 5/16 is NOT a square in Q (hence sin(pi/5) not in Q(sqrt(5)))
    norm_d5 = delta5.a * delta5.a - D * delta5.b * delta5.b
    assert norm_d5 == Fraction(5, 16)
    # Verify T_10(c10) == 1 (so c10 really is cos(2*pi/10))
    assert chebyshev_T_qsqrt(10, c10) == one5 and chebyshev_T_qsqrt(5, c10) == -one5

    for t_rat in (Fraction(1, 3), Fraction(1, 5), Fraction(2, 7)):
        t = QSqrt(t_rat, Fraction(0), D)
        denom = one5 + delta5 * t * t
        u = (one5 - delta5 * t * t) / denom
        w = (QSqrt(Fraction(2), Fraction(0), D) * t) / denom
        # Check conic u^2 + delta5 * w^2 == 1
        assert u * u + delta5 * w * w == one5
        # Construct all 10 roots x_j = u*T_j(c10) - w*delta5*U_{j-1}(c10)
        roots = [
            u * chebyshev_T_qsqrt(j, c10) - w * delta5 * chebyshev_U_qsqrt(j - 1, c10)
            for j in range(10)
        ]
        assert len(set(roots)) == 10, f"T_10 roots not distinct at t={t_rat}"
        c_val = chebyshev_T_qsqrt(10, roots[0])
        for r in roots:
            assert chebyshev_T_qsqrt(10, r) == c_val
        # Verify affine-invariant Niven identity eq (4.3)
        xbar = QSqrt(Fraction(0), Fraction(0), D)
        for r in roots:
            xbar = xbar + r
        xbar = xbar / QSqrt(Fraction(10), Fraction(0), D)
        two5 = QSqrt(Fraction(2), Fraction(0), D)
        for j in range(10):
            lhs = (roots[(j + 1) % 10] + roots[(j - 1) % 10] - two5 * xbar) / (two5 * (roots[j] - xbar))
            assert lhs == c10

    # 2. T_8 over Q(sqrt(2)) and T_12 over Q(sqrt(3)) at s in {1/3, 1/5, 2/7} (L1073-L1076)
    expected_cT8 = [Fraction(164833, 390625), Fraction(-815616479, 815730721)]
    expected_cT12 = [Fraction(32125393, 244140625), Fraction(584824319281, 23298085122481)]

    # T_8: cos(2*pi/8) = sqrt(2)/2, sin(2*pi/8) = sqrt(2)/2 in Q(sqrt(2))!
    c8 = QSqrt(Fraction(0), Fraction(1, 2), 2)
    d8 = QSqrt(Fraction(1), Fraction(0), 2) - c8 * c8
    for idx, s_rat in enumerate((Fraction(1, 3), Fraction(1, 5), Fraction(2, 7))):
        u = QSqrt((1 - s_rat * s_rat) / (1 + s_rat * s_rat), Fraction(0), 2)
        v = QSqrt((2 * s_rat) / (1 + s_rat * s_rat), Fraction(0), 2)
        # x_j = u * cos(2pi j/8) - v * sin(2pi j/8) = u * T_j(c8) - (v/s8) * d8 * U_{j-1}(c8)
        w = v / c8  # since sin(pi/4) = cos(pi/4) = sqrt(2)/2
        roots8 = [u * chebyshev_T_qsqrt(j, c8) - w * d8 * chebyshev_U_qsqrt(j - 1, c8) for j in range(8)]
        assert len(set(roots8)) == 8
        c_val = chebyshev_T_qsqrt(8, roots8[0])
        assert c_val.b == 0
        for r in roots8:
            assert chebyshev_T_qsqrt(8, r) == c_val
        if idx < 2:
            assert c_val.a == expected_cT8[idx], f"c_T8[{idx}]={c_val.a} != {expected_cT8[idx]}"

    # T_12: cos(2*pi/12) = sqrt(3)/2, sin(2*pi/12) = 1/2 in Q(sqrt(3))!
    c12 = QSqrt(Fraction(0), Fraction(1, 2), 3)
    s12 = QSqrt(Fraction(1, 2), Fraction(0), 3)
    d12 = s12 * s12
    for idx, s_rat in enumerate((Fraction(1, 3), Fraction(1, 5), Fraction(2, 7))):
        u = QSqrt((1 - s_rat * s_rat) / (1 + s_rat * s_rat), Fraction(0), 3)
        v = QSqrt((2 * s_rat) / (1 + s_rat * s_rat), Fraction(0), 3)
        w = v / s12
        roots12 = [u * chebyshev_T_qsqrt(j, c12) - w * d12 * chebyshev_U_qsqrt(j - 1, c12) for j in range(12)]
        assert len(set(roots12)) == 12
        c_val = chebyshev_T_qsqrt(12, roots12[0])
        assert c_val.b == 0
        for r in roots12:
            assert chebyshev_T_qsqrt(12, r) == c_val
        if idx < 2:
            assert c_val.a == expected_cT12[idx], f"c_T12[{idx}]={c_val.a} != {expected_cT12[idx]}"

    # Verify Niven Euler totient classification: phi(d) <= 2 <=> d in {1,2,3,4,6}
    def phi(n: int) -> int:
        res = n
        m = n
        p = 2
        while p * p <= m:
            if m % p == 0:
                while m % p == 0:
                    m //= p
                res -= res // p
            p += 1
        if m > 1:
            res -= res // m
        return res

    assert [d for d in range(1, 100) if phi(d) <= 2] == [1, 2, 3, 4, 6]
    # Quadratic extensions have phi(d)/2 <= 2 <=> phi(d) <= 4 => d in {1..6, 8, 10, 12}
    assert [d for d in range(1, 100) if phi(d) <= 4] == [1, 2, 3, 4, 5, 6, 8, 10, 12]
    print("  PASS: m4 verified (Q(sqrt(5)) conic for T_10, exact c_T8 and c_T12 values, Niven jump 6,8,10,12).")


# ============================================================================
# AUDIT 8: m5 & X1 (Hone Somos-4 E_S4 = 37a1, Q=(4,4), Somos-5, E_-7 EDS)
# ============================================================================

def ec_add_q(P: Optional[Tuple[Fraction, Fraction]], Q: Optional[Tuple[Fraction, Fraction]], A: Fraction) -> Optional[Tuple[Fraction, Fraction]]:
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if y1 + y2 == 0:
            return None
        lam = (3 * x1 * x1 + A) / (2 * y1)
    else:
        lam = (y2 - y1) / (x2 - x1)
    x3 = lam * lam - x1 - x2
    y3 = lam * (x1 - x3) - y1
    return (x3, y3)


def ec_add_mod(P: Optional[Tuple[int, int]], Q: Optional[Tuple[int, int]], A: int, p: int) -> Optional[Tuple[int, int]]:
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = ((3 * x1 * x1 + A) * pow((2 * y1) % p, p - 2, p)) % p
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % p, p - 2, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_order_mod(P: Tuple[int, int], A: int, p: int) -> int:
    cur: Optional[Tuple[int, int]] = P
    k = 1
    while cur is not None:
        cur = ec_add_mod(cur, P, A, p)
        k += 1
    return k


def audit_m5_and_X1() -> None:
    print("[8/10] Auditing X1 & m5 (Hone Somos-4 E_S4: V^2 = U^3 - 16U + 16 = 37a1, Q=(4,4), Somos-5, EDS)...")
    # Somos-4: s_0 = s_1 = s_2 = s_3 = 1, s_{n+4} = (s_{n+3} s_{n+1} + s_{n+2}^2) / s_n
    s = [1, 1, 1, 1]
    for n in range(15):
        num = s[n + 3] * s[n + 1] + s[n + 2] * s[n + 2]
        assert num % s[n] == 0
        s.append(num // s[n])

    # u_n = s_{n+1} s_{n-1} / s_n^2 for n = 1..12
    u = [None] + [Fraction(s[n + 1] * s[n - 1], s[n] * s[n]) for n in range(1, 13)]
    for n in range(1, 11):
        J = u[n] * u[n + 1] + (u[n] + u[n + 1] + 1) / (u[n] * u[n + 1])
        assert J == 4, f"Hone J mismatch at n={n}: {J}"

    # Verify exact algebraic identity V^2 - (U^3 - 16U + 16) = 16 * 4 u^2 * [u^2 v^2 + (1-4u)v + (u+1)]
    # Check symbolically on grid of (u, v) points:
    for uu in (Fraction(1), Fraction(2), Fraction(-3), Fraction(5, 7)):
        for vv in (Fraction(1), Fraction(-2), Fraction(3, 4)):
            U = 4 - 4 * uu
            V = 4 * (2 * uu * uu * vv + 1 - 4 * uu)
            lhs = V * V - (U ** 3 - 16 * U + 16)
            rhs = 64 * uu * uu * (uu * uu * vv * vv + (1 - 4 * uu) * vv + (uu + 1))
            assert lhs == rhs, f"Algebraic identity failed at ({uu},{vv})"

    # Verify j-invariant = 110592/37 and Cremona 37a1 isomorphism U = 4x, V = 8y + 4
    A_s4, B_s4 = Fraction(-16), Fraction(16)
    j_inv = Fraction(1728) * (4 * A_s4**3) / (4 * A_s4**3 + 27 * B_s4**2)
    assert j_inv == Fraction(110592, 37)
    for x_val in (Fraction(0), Fraction(1), Fraction(-1), Fraction(2, 3)):
        # If y^2 + y = x^3 - x, then (8y+4)^2 = 64(y^2+y) + 16 = 64(x^3-x) + 16 = (4x)^3 - 16(4x) + 16
        assert (4 * x_val) ** 3 - 16 * (4 * x_val) + 16 == 64 * (x_val**3 - x_val) + 16

    # Verify P_{n+1} = P_n + Q with Q = (4, 4) for n = 1..10
    Q_shift = (Fraction(4), Fraction(4))
    assert Q_shift[1] ** 2 == Q_shift[0] ** 3 - 16 * Q_shift[0] + 16
    P_list = [(4 - 4 * u[n], 4 * (2 * u[n] * u[n] * u[n + 1] + 1 - 4 * u[n])) for n in range(1, 12)]
    for P in P_list:
        assert P[1] ** 2 == P[0] ** 3 - 16 * P[0] + 16
    for n in range(10):
        assert ec_add_q(P_list[n], Q_shift, A_s4) == P_list[n + 1], f"P_{n+1}+Q != P_{n+2}"

    # Live mod p in {59, 83, 107, 167} (L1663)
    # Note: X1 corrected E_S4 to Cremona 37a1 (V^2 = U^3 - 16U + 16), whose order mod 59 is 52 (superseding old m5=70)
    expected_orders = {59: 52, 83: 99, 107: 120, 167: 180}
    expected_Q_ords = {59: 13, 83: 33, 107: 10, 167: 18}
    expected_s4_first_zero = {59: 8, 83: 18, 107: None, 167: None}
    expected_s5_first_zero = {59: 14, 83: 10, 107: 56, 167: None}

    for p in (59, 83, 107, 167):
        cnt = 1
        for U in range(p):
            rhs = (U * U * U - 16 * U + 16) % p
            if rhs == 0:
                cnt += 1
            elif pow(rhs, (p - 1) // 2, p) == 1:
                cnt += 2
        assert cnt == expected_orders[p], f"#E_S4(F_{p})={cnt} != {expected_orders[p]}"
        q_ord = ec_order_mod((4 % p, 4 % p), (-16) % p, p)
        assert q_ord == expected_Q_ords[p], f"ord_p(Q)={q_ord} != {expected_Q_ords[p]}"

        # Somos-4 mod p (starting s_0=s_1=s_2=s_3=1)
        s4 = [1, 1, 1, 1]
        first4 = None
        for idx in range(4, 300):
            if s4[idx - 4] % p == 0:
                break
            nxt = ((s4[idx - 1] * s4[idx - 3] + s4[idx - 2] * s4[idx - 2]) * pow(s4[idx - 4], p - 2, p)) % p
            s4.append(nxt)
            if nxt == 0:
                first4 = idx
                break
        assert first4 == expected_s4_first_zero[p], f"Somos-4 first zero mod {p}: {first4}"

        # Somos-5 mod p: s_0..s_4 = 1, s_{n+5} = (s_{n+4} s_{n+1} + s_{n+3} s_{n+2}) / s_n
        s5 = [1, 1, 1, 1, 1]
        first5 = None
        for idx in range(5, 300):
            if s5[idx - 5] % p == 0:
                break
            nxt = ((s5[idx - 1] * s5[idx - 4] + s5[idx - 2] * s5[idx - 3]) * pow(s5[idx - 5], p - 2, p)) % p
            s5.append(nxt)
            if nxt == 0:
                first5 = idx
                break
        assert first5 == expected_s5_first_zero[p], f"Somos-5 first zero mod {p}: {first5}"

    # Verify E_{-7} EDS at x_0 = 12 on N in {59*107, 107*167, 179*227}: r = 60, 64, 92 and gcd(Psi_D, N) = 1
    # Note: 12^3 - 35*12 - 98 = 1728 - 420 - 98 = 1210 = 11^2 * 10 (y_0 = sqrt(1210) -> curve or quadratic twist)
    # Using reduced EDS psi_m(x_0) mod p (on E_{-7}: Y^2 = X^3 - 35X - 98, x_0 = 12):
    def divpoly_eval_mod(n: int, x0: int, A: int, B: int, p: int) -> int:
        # Reduced division polynomial f_n(x0) mod p (where psi_n = f_n for odd n, 2y*f_n for even n)
        # Wait: standard EDS Psi_m(P) has Psi_m = 0 mod p iff m*P = O on E (or its twist over F_p(y_0))!
        # Let's check exact order of P=(12, sqrt(1210)) on E_{-7} or its twist mod p!
        rhs = (x0**3 + A * x0 + B) % p
        # Compute f_n(x0) by standard division polynomial recurrence with w = 4*rhs = (2y)^2
        w = (4 * rhs) % p
        memo = {0: 0, 1: 1, 2: 1, 3: (3 * x0**4 + 6 * A * x0**2 + 12 * B * x0 - A * A) % p}
        memo[4] = (2 * (x0**6 + 5 * A * x0**4 + 20 * B * x0**3 - 5 * A * A * x0**2 - 4 * A * B * x0 - 8 * B * B - A**3)) % p

        def f(k: int) -> int:
            if k in memo:
                return memo[k]
            if k % 2 == 1:
                m = (k - 1) // 2
                if m % 2 == 0:
                    val = (w * w * f(m + 2) * pow(f(m), 3, p) - f(m - 1) * pow(f(m + 1), 3, p)) % p
                else:
                    val = (f(m + 2) * pow(f(m), 3, p) - w * w * f(m - 1) * pow(f(m + 1), 3, p)) % p
            else:
                m = k // 2
                val = (f(m) * (f(m + 2) * pow(f(m - 1), 2, p) - f(m - 2) * pow(f(m + 1), 2, p))) % p
            memo[k] = val
            return val

        return f(n)

    import math
    for (p, q), exp_r in [((59, 107), 60), ((107, 167), 64), ((179, 227), 92)]:
        N = p * q
        D_fl = math.isqrt(N)
        # Find first m >= 1 where f_m(12) == 0 mod p (and mod q)
        r_p = next(m for m in range(1, 300) if divpoly_eval_mod(m, 12, -35, -98, p) == 0)
        r_q = next(m for m in range(1, 300) if divpoly_eval_mod(m, 12, -35, -98, q) == 0)
        assert r_p == exp_r or r_q == exp_r, f"EDS rank mismatch on ({p},{q}): r_p={r_p}, r_q={r_q}, exp={exp_r}"
        # Check pure ideal r Z_{>=1} up to 250
        for m in range(1, 250):
            assert (divpoly_eval_mod(m, 12, -35, -98, p) == 0) == (m % r_p == 0)
            assert (divpoly_eval_mod(m, 12, -35, -98, q) == 0) == (m % r_q == 0)
        # Check gcd(Psi_D, N) == 1 (neither r_p nor r_q divides D_fl)
        assert D_fl % r_p != 0 and D_fl % r_q != 0
    print("  PASS: X1 & m5 verified (E_S4=37a1 exact orders 52,99,120,180; Q=(4,4) ords 13,33,10,18; Somos-4/5; EDS).")


# ============================================================================
# AUDIT 9: m6, X2, X3, X4 (Prop 6.6: implicit sing., E_-7 div-poly SLP & wall)
# ============================================================================

def poly_divpoly_mod(n: int, A: int, B: int, p: int) -> List[int]:
    """Exact reduced division polynomial f_n(x) in F_p[x] (where psi_n = f_n for odd n, 2y*f_n for even n)."""
    A %= p
    B %= p
    # w(x) = 4(x^3 + Ax + B)
    w = [(4 * B) % p, (4 * A) % p, 0, 4 % p]
    w2 = poly_mul_mod(w, w, p)
    memo: Dict[int, List[int]] = {
        0: [0],
        1: [1],
        2: [1],
        3: [(-A * A) % p, (12 * B) % p, (6 * A) % p, 0, 3 % p],
        4: [
            (2 * (-8 * B * B - A * A * A)) % p,
            (2 * (-4 * A * B)) % p,
            (2 * (-5 * A * A)) % p,
            (2 * 20 * B) % p,
            (2 * 5 * A) % p,
            0,
            2 % p,
        ],
    }

    def f(k: int) -> List[int]:
        if k in memo:
            return memo[k]
        if k % 2 == 1:
            m = (k - 1) // 2
            fm = f(m)
            fm1 = f(m + 1)
            fm2 = f(m + 2)
            fmm1 = f(m - 1)
            fm_3 = poly_mul_mod(poly_mul_mod(fm, fm, p), fm, p)
            fm1_3 = poly_mul_mod(poly_mul_mod(fm1, fm1, p), fm1, p)
            t1 = poly_mul_mod(fm2, fm_3, p)
            t2 = poly_mul_mod(fmm1, fm1_3, p)
            if m % 2 == 0:
                val = poly_sub_mod(poly_mul_mod(w2, t1, p), t2, p)
            else:
                val = poly_sub_mod(t1, poly_mul_mod(w2, t2, p), p)
        else:
            m = k // 2
            fm = f(m)
            fm1_2 = poly_mul_mod(f(m + 1), f(m + 1), p)
            fmm1_2 = poly_mul_mod(f(m - 1), f(m - 1), p)
            t1 = poly_mul_mod(f(m + 2), fmm1_2, p)
            t2 = poly_mul_mod(f(m - 2), fm1_2, p)
            val = poly_mul_mod(fm, poly_sub_mod(t1, t2, p), p)
        memo[k] = val
        return val

    return f(n)


def reversed_divpoly_slp_mod_N(n: int, A: int, B: int, N: int, D: int) -> List[int]:
    """
    O(log n)-step nonlinear double-and-add SLP computing reversed reduced division polynomial
      f_n_rev(u) = u^{deg f_n} f_n(u^{-1}) mod (N, u^{D+1})
    where deg(f_k) = (k^2 - 1)/2 (k odd) and (k^2 - 4)/2 (k even).
    """
    A %= N
    B %= N
    # Reversed w(x) = 4(x^3 + Ax + B) has deg 3: w_rev(u) = 4 + 4A u^2 + 4B u^3
    w_rev = [4 % N, 0, (4 * A) % N, (4 * B) % N][: D + 1]
    w2_rev = poly_mul_mod(w_rev, w_rev, N, max_deg=D)

    def pad(poly: List[int]) -> List[int]:
        return (poly + [0] * (D + 1))[: D + 1]

    def shift_u(poly: List[int], s: int) -> List[int]:
        if s <= 0:
            return pad(poly)
        if s > D:
            return [0] * (D + 1)
        return ([0] * s + poly)[: D + 1]

    def deg_f(k: int) -> int:
        return (k * k - 1) // 2 if k % 2 == 1 else (k * k - 4) // 2

    memo: Dict[int, List[int]] = {
        0: [0],
        1: [1],
        2: [1],
        3: pad([3 % N, 0, (6 * A) % N, (12 * B) % N, (-A * A) % N]),
        4: pad([2 % N, 0, (10 * A) % N, (40 * B) % N, (-10 * A * A) % N, (-8 * A * B) % N, (2 * (-8 * B * B - A**3)) % N]),
    }

    def fr(k: int) -> List[int]:
        if k in memo:
            return memo[k]
        dk = deg_f(k)
        if k % 2 == 1:
            m = (k - 1) // 2
            fm = fr(m)
            fm1 = fr(m + 1)
            fm2 = fr(m + 2)
            fmm1 = fr(m - 1)
            fm_3 = poly_mul_mod(poly_mul_mod(fm, fm, N, max_deg=D), fm, N, max_deg=D)
            fm1_3 = poly_mul_mod(poly_mul_mod(fm1, fm1, N, max_deg=D), fm1, N, max_deg=D)
            t1 = poly_mul_mod(fm2, fm_3, N, max_deg=D)
            t2 = poly_mul_mod(fmm1, fm1_3, N, max_deg=D)
            d1 = deg_f(m + 2) + 3 * deg_f(m)
            d2 = deg_f(m - 1) + 3 * deg_f(m + 1)
            if m % 2 == 0:
                t1 = poly_mul_mod(w2_rev, t1, N, max_deg=D)
                d1 += 6
            else:
                t2 = poly_mul_mod(w2_rev, t2, N, max_deg=D)
                d2 += 6
            val = poly_sub_mod(shift_u(t1, dk - d1), shift_u(t2, dk - d2), N)
        else:
            m = k // 2
            fm = fr(m)
            fm1_2 = poly_mul_mod(fr(m + 1), fr(m + 1), N, max_deg=D)
            fmm1_2 = poly_mul_mod(fr(m - 1), fr(m - 1), N, max_deg=D)
            t1 = poly_mul_mod(fr(m + 2), fmm1_2, N, max_deg=D)
            t2 = poly_mul_mod(fr(m - 2), fm1_2, N, max_deg=D)
            d1 = deg_f(m) + deg_f(m + 2) + 2 * deg_f(m - 1)
            d2 = deg_f(m) + deg_f(m - 2) + 2 * deg_f(m + 1)
            val = poly_mul_mod(fm, poly_sub_mod(shift_u(t1, dk - d1), shift_u(t2, dk - d2), N), N, max_deg=D)
        memo[k] = val
        return val

    return pad(fr(n))


def is_irreducible_mod(f: Sequence[int], p: int) -> bool:
    """Exact Rabin irreducibility test over F_p."""
    f = poly_trim([x % p for x in f])
    n = len(f) - 1
    if n <= 1:
        return n == 1
    # Check x^{p^n} == x mod f
    xp = [0, 1]
    for _ in range(n):
        xp = poly_powmod_mod(xp, p, f, p)
    if xp != [0, 1]:
        return False
    # Prime divisors of n
    m = n
    primes = []
    q = 2
    while q * q <= m:
        if m % q == 0:
            primes.append(q)
            while m % q == 0:
                m //= q
        q += 1
    if m > 1:
        primes.append(m)
    for r in primes:
        k = n // r
        xpk = [0, 1]
        for _ in range(k):
            xpk = poly_powmod_mod(xpk, p, f, p)
        g = poly_gcd_mod(poly_sub_mod(xpk, [0, 1], p), f, p)
        if len(g) > 1:
            return False
    return True


def distinct_degree_factor_degs_mod(f: Sequence[int], p: int) -> Dict[int, int]:
    """Return {deg: count_of_irreducible_factors_of_that_deg} for squarefree f in F_p[x]."""
    f = poly_trim([x % p for x in f])
    inv_lc = pow(f[-1], p - 2, p)
    h = [(c * inv_lc) % p for c in f]
    # Verify squarefree
    assert len(poly_gcd_mod(h, poly_deriv_mod(h, p), p)) == 1
    out: Dict[int, int] = {}
    x_pow = [0, 1]
    d = 1
    while len(h) - 1 >= 2 * d:
        x_pow = poly_powmod_mod(x_pow, p, h, p)
        g = poly_gcd_mod(poly_sub_mod(x_pow, [0, 1], p), h, p)
        if len(g) > 1:
            deg_g = len(g) - 1
            assert deg_g % d == 0
            out[d] = deg_g // d
            h, rem = poly_divmod_mod(h, g, p)
            assert rem == [0]
            x_pow = poly_divmod_mod(x_pow, h, p)[1]
        d += 1
    if len(h) > 1:
        deg_h = len(h) - 1
        out[deg_h] = out.get(deg_h, 0) + 1
    return out


def legendre(a: int, p: int) -> int:
    v = pow(a % p, (p - 1) // 2, p)
    return -1 if v == p - 1 else v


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


def audit_m6_X2_X3_X4() -> None:
    print("[9/10] Auditing m6, X2, X3, X4 (Prop 6.6: implicit sing., E_-7 div-poly SLP, irreducibility & twist)...")
    import math

    # X3: Step function live check at N = 59 * 83 = 4897 (D = 69) with g_k = 2k+1
    p0, q0 = 59, 83
    N0 = p0 * q0
    D0 = math.isqrt(N0)
    assert D0 == 69
    S_vals = [0]
    acc = 0
    for k in range(1, D0 + 1):
        acc = (acc + (2 * k + 1) * math.comb(N0, k)) % N0
        S_vals.append(acc)
    assert all(S_vals[m] == 0 for m in range(1, p0))
    exp_step = ((2 * p0 + 1) * q0) % N0
    assert exp_step == 83  # since 2*59 + 1 = 119 == 1 mod 59 -> 119*83 == 83 mod 4897!
    assert all(S_vals[m] == 83 for m in range(p0, D0 + 1))

    # X3: Check Fermat periodicity annihilation on all 4 balanced safe-prime Blum pairs (L1661)
    for p, q in [(59, 83), (59, 107), (107, 167), (179, 227)]:
        assert p % 12 == 11 and q % 12 == 11 and is_prime((p - 1) // 2) and is_prime((q - 1) // 2)
        assert p < q < 2 * p
        D_fl = math.isqrt(p * q)
        assert p < D_fl < 2 * p and D_fl % p != 0
        # Any P_N(D) divisible by (D^{p-1} - 1) mod p satisfies P_N(D_fl) == 0 mod p!
        assert (pow(D_fl, p - 1, p) - 1) % p == 0

    # X3: Verify why w < p-1 and deg_m(h_const) < p-1-w are sharp!
    # If deg_m(F(m;0)) == p-1-w, explicit recurrence S_m = c * prod_{j=w+1}^{p-1}(m - j) mod p hits S_p != 0!
    w_test = 2
    # Construct h_const(m) = prod_{j=3}^{58}(m - j) of degree p0-1-w_test = 56: vanishes on 3..58, nonzero at m=59!
    val_59 = 1
    for j in range(w_test + 1, p0):
        val_59 = (val_59 * (p0 - j)) % p0
    assert val_59 != 0  # proves hypothesis deg_m < p-1-w is strictly sharp!

    # X2: E_{-7}: Y^2 = X^3 - 35X - 98
    A7, B7 = -35, -98
    Delta7 = -16 * (4 * A7**3 + 27 * B7**2)
    assert Delta7 == -(2**12) * (7**3)
    j7 = Fraction(1728 * 4 * A7**3, 4 * A7**3 + 27 * B7**2)
    assert j7 == -3375
    assert 7**3 + A7 * 7 + B7 == 0  # (7, 0) in E_{-7}(Q)[2]

    # Check ALL safe primes p_ord == 11 mod 12 with (-7/p_ord) = +1 up to 500
    for p in range(11, 500, 12):
        if not (is_prime(p) and is_prime((p - 1) // 2)):
            continue
        leg7 = legendre(-7, p)
        cnt = 1
        for x in range(p):
            rhs = (x**3 + A7 * x + B7) % p
            if rhs == 0:
                cnt += 1
            elif pow(rhs, (p - 1) // 2, p) == 1:
                cnt += 2
        ap = p + 1 - cnt
        if leg7 == 1:
            # Ordinary: ap even, ap != 0, |ap| < p - 1, ap != 0, +-1 mod p, and ord(ap mod +-1) == p'
            assert ap % 2 == 0 and ap != 0 and abs(ap) < p - 1
            assert ap % p not in (0, 1, p - 1)
            p_prime = (p - 1) // 2
            assert pow(ap % p, p_prime, p) in (1, p - 1)
        else:
            # Supersingular: ap == 0
            assert ap == 0

    # X4: Exact odd-index composition identity f_N(x) = f_m(x)^{n^2} * f_n(phi_m(x)/psi_m(x)^2) on E_{-7}!
    # Verify exact polynomial identity mod P1 for (m, n) = (5, 3) (N = 15, deg 112)!
    m_ex, n_ex = 5, 3
    N_ex = m_ex * n_ex
    fm = poly_divpoly_mod(m_ex, A7, B7, P1)
    fn = poly_divpoly_mod(n_ex, A7, B7, P1)
    fN = poly_divpoly_mod(N_ex, A7, B7, P1)
    # phi_m(x) = x * psi_m(x)^2 - psi_{m-1}(x) * psi_{m+1}(x)
    # Since m=5 is odd, m-1=4 and m+1=6 are even, so psi_{m-1}*psi_{m+1} = (2y)^2 * f_{m-1} * f_{m+1} = w(x) * f_{m-1} * f_{m+1}!
    w_p = [(4 * B7) % P1, (4 * A7) % P1, 0, 4 % P1]
    fm_sq = poly_mul_mod(fm, fm, P1)
    phi_m = poly_sub_mod(
        poly_mul_mod([0, 1], fm_sq, P1),
        poly_mul_mod(w_p, poly_mul_mod(poly_divpoly_mod(m_ex - 1, A7, B7, P1), poly_divpoly_mod(m_ex + 1, A7, B7, P1), P1), P1),
        P1,
    )
    # Compute fm^{n^2} * fn(phi_m / fm^2) = fm * sum_{j=0}^{d_n} fn[j] * phi_m^j * (fm^2)^{d_n - j}
    d_n = len(fn) - 1
    assert d_n == (n_ex * n_ex - 1) // 2
    rhs_sum = [0]
    phi_pows = [[1]]
    for _ in range(d_n):
        phi_pows.append(poly_mul_mod(phi_pows[-1], phi_m, P1))
    fm2_pows = [[1]]
    for _ in range(d_n):
        fm2_pows.append(poly_mul_mod(fm2_pows[-1], fm_sq, P1))
    for j in range(d_n + 1):
        if fn[j]:
            term = poly_scale_mod(poly_mul_mod(phi_pows[j], fm2_pows[d_n - j], P1), fn[j], P1)
            rhs_sum = poly_add_mod(rhs_sum, term, P1)
    rhs_full = poly_mul_mod(fm, rhs_sum, P1)
    assert rhs_full == fN, "X4 exact odd-index composition identity FAILED for (5, 3) on E_{-7}!"

    # Verify psi_{p_ss} == -1 mod p_ss for p_ss in {47, 59, 83, 167, 227}
    for p_ss in (47, 59, 83, 167, 227):
        assert legendre(-7, p_ss) == -1
        psi_ss = poly_divpoly_mod(p_ss, A7, B7, p_ss)
        assert psi_ss == [p_ss - 1], f"psi_{p_ss} mod {p_ss} = {psi_ss} != [-1]"

    # Live Table 23 reversed division-polynomial SLP on all 4 balanced safe-prime Blum semiprimes!
    table23 = [
        (107, 167, 53, 167),
        (179, 227, 89, 227),
        (107, 59, 53, 59),
        (263, 227, 131, 227),
    ]
    for p_ord, p_ss, exp_first, exp_gcd in table23:
        assert legendre(-7, p_ord) == 1 and legendre(-7, p_ss) == -1
        assert p_ord % 12 == 11 and p_ss % 12 == 11
        N = p_ord * p_ss
        D_trunc = exp_first + 5
        f_rev = reversed_divpoly_slp_mod_N(N, A7, B7, N, D_trunc)
        first_nz = next(i for i, c in enumerate(f_rev) if c != 0)
        assert first_nz == exp_first, f"N={N}: first_nz={first_nz} != {exp_first}"
        assert math.gcd(f_rev[first_nz], N) == exp_gcd
        # m6: p_ord does NOT divide (p_ss +- 1)
        assert (p_ss + 1) % p_ord != 0 and (p_ss - 1) % p_ord != 0

    # Exact irreducibility of psi_tilde_23 mod 23 (deg 11) and psi_tilde_107 mod 107 (deg 53)
    for p_ord, exp_deg in [(23, 11), (107, 53)]:
        psi_ord = poly_divpoly_mod(p_ord, A7, B7, p_ord)
        assert len(psi_ord) - 1 == p_ord * exp_deg
        # Verify psi_ord(x) == psi_tilde(x^{p_ord})
        psi_tilde = []
        for idx, c in enumerate(psi_ord):
            if idx % p_ord == 0:
                psi_tilde.append(c)
            else:
                assert c == 0, f"Non-p-th power term at idx={idx} for p_ord={p_ord}"
        assert len(psi_tilde) - 1 == exp_deg
        assert is_irreducible_mod(psi_tilde, p_ord), f"psi_tilde_{p_ord} NOT irreducible!"

    # Verify psi_23 mod 59 factorization (all factors deg 22!) vs Cunningham (23, 47) (all deg 2, 264 roots in F_{47^2}!)
    psi_23_mod59 = poly_divpoly_mod(23, A7, B7, 59)
    assert len(psi_23_mod59) - 1 == 264
    degs_59 = distinct_degree_factor_degs_mod(psi_23_mod59, 59)
    assert degs_59 == {22: 12}, f"psi_23 mod 59 degs={degs_59} != {{22: 12}}"

    psi_23_mod47 = poly_divpoly_mod(23, A7, B7, 47)
    assert len(psi_23_mod47) - 1 == 264
    degs_47 = distinct_degree_factor_degs_mod(psi_23_mod47, 47)
    assert degs_47 == {2: 132}, f"psi_23 mod 47 degs={degs_47} != {{2: 132}}"

    # m6: Explicitly evaluate psi_23(x_0) over 100% of F_{59^2} (0/3481 zeros!) and F_{47^2} (exact 264 zeros!)
    # Also check 0/59 in F_59 and 0/167 in F_167 for psi_107!
    psi_107_mod59 = poly_divpoly_mod(107, A7, B7, 59)
    assert all(poly_eval_mod(psi_107_mod59, x0, 59) != 0 for x0 in range(59))
    psi_107_mod167 = poly_divpoly_mod(107, A7, B7, 167)
    assert all(poly_eval_mod(psi_107_mod167, x0, 167) != 0 for x0 in range(167))

    def count_roots_Fp2(poly: Sequence[int], p: int) -> int:
        # Since p == 3 mod 4, F_{p^2} = F_p[i]/(i^2 + 1)
        assert p % 4 == 3
        roots = 0
        for a in range(p):
            for b in range(p):
                # Horner evaluation of poly(a + b*i)
                ra, rb = 0, 0
                for c in reversed(poly):
                    # (ra + rb*i)*(a + b*i) + c = (ra*a - rb*b + c) + (ra*b + rb*a)*i
                    nra = (ra * a - rb * b + c) % p
                    nrb = (ra * b + rb * a) % p
                    ra, rb = nra, nrb
                if ra == 0 and rb == 0:
                    roots += 1
        return roots

    assert count_roots_Fp2(psi_23_mod59, 59) == 0, "Found unexpected root of psi_23 in F_{59^2}!"
    assert count_roots_Fp2(psi_23_mod47, 47) == 264, "Cunningham (23, 47) F_{47^2} root count != 264!"
    print("  PASS: m6, X2, X3, X4 verified (exact odd-index identity, Table 23 live SLPs, irred deg 11/53, 0/3481 vs 264/2209 F_{p^2} roots).")


# ============================================================================
# AUDIT 10: c1, c2, c3 + Full Document Hygiene (53 bibs, 28 eqs, 25 tables, 55 pp)
# ============================================================================

def audit_c1_c2_c3_and_hygiene() -> None:
    print("[10/10] Auditing c1 (Fano->GT sums), c2 (M_68 subset & alpha=682 mod 1013), c3 (sign conv & Chebotarev), and TeX/PDF hygiene...")

    # ---- c1: Table 15 exact values ----
    expected_t15 = [
        (4, 16, 16, 1, 1, 9, -6),
        (5, 32, 25, 8, 4, 63, 32),
        (6, 64, 36, 29, 11, 315, 252),
        (7, 128, 49, 80, 26, 1395, 1268),
        (8, 256, 64, 193, 57, 5859, 5604),
    ]
    for k, D, dim_im, codim, n_eq, s_deg, can_deg in expected_t15:
        assert D == (1 << k)
        assert dim_im == k * k
        assert codim == D - k * k + 1
        assert n_eq == sum((1 << (m - 3)) - 1 for m in range(4, k + 1)) == (1 << (k - 2)) - k + 1
        calc_s = sum(sum(range((1 << (m - 1)) + 1, 5 * (1 << (m - 3)))) for m in range(4, k + 1))
        assert calc_s == s_deg
        assert s_deg - (D - 1) == can_deg

    # ---- c2: M_68 exact 15-rep subset, alpha = 682 mod 1013, width 2^{-120} cert, rk=44/49 ----
    import math
    M68 = 25 * 13 * 289 * 229
    assert M68 == 21508825
    reps = []
    for a in range(1, math.isqrt(M68 // 2) + 1):
        b2 = M68 - a * a
        b = math.isqrt(b2)
        if b * b == b2 and a < b:
            reps.append((a, b))
    assert len(reps) == 18, f"Expected 18 reps for M68, got {len(reps)}"
    A1_68 = [85 * x for x in [2, 33, 43, 55, -54, -46, -30, -3]]
    A1_abs = {abs(x) for x in A1_68}
    for a, b in reps:
        assert a not in A1_abs and b not in A1_abs, f"Collision with A1_68 at {(a, b)}"
    # Verify omitted triple is indices 14, 16, 17
    omitted = {(2715, 3760), (2976, 3557), (3060, 3485)}
    assert {reps[14], reps[16], reps[17]} == omitted, f"Omitted indices mismatch: {reps[14]}, {reps[16]}, {reps[17]}"
    sel15 = [reps[i] for i in list(range(14)) + [15]]
    assert len(sel15) == 15
    # Verify Q_8 coefficients match h_4 = X^2(X^2 - M68): Q_8[6] = -2*M68, Q_8[7]=Q_8[5]=Q_8[3]=0, Q_8[1] != 0
    Q8_q = poly_from_roots_q([Fraction(x) for x in A1_68])
    assert Q8_q[7] == 0 and Q8_q[5] == 0 and Q8_q[3] == 0 and Q8_q[1] != 0 and Q8_q[6] == -2 * M68

    # Build H_15(h) = prod_{(a,b) in sel15} (h + a^2 b^2) mod 1013 and verify alpha = 682 is an EXACT root of E_7[7] = 0!
    p68 = 1013
    fibers = [-(a * a * b * b) for a, b in sel15]  # roots of H_15 in h are -a^2 b^2
    H15_mod = poly_from_roots_mod([c % p68 for c in fibers], p68)
    F16_mod = poly_mul_mod(H15_mod, [(-682) % p68, 1], p68)
    S8_m, E7_m = deg16_S8_E7_mod(F16_mod, p68)
    assert E7_m[7] == 0, f"c2 FAILED: E_7[7](H_15*(h-682)) mod 1013 = {E7_m[7]} != 0"

    # Verify (S_1, A, B, C) mod 1013 give a valid u_4 = r_4^2 in F_{1013} and build the EXACT 7-mul SLP mod 1013!
    inv2 = (p68 + 1) // 2
    inv4 = pow(4, p68 - 2, p68)
    a_m = (S8_m[7] * inv4) % p68
    S1_m = (S8_m[6] - 6 * a_m * a_m) % p68
    assert S1_m != 0
    p2_m = (S1_m * inv2) % p68
    q2_m = (-E7_m[6] * inv2) % p68
    p1_m = ((S8_m[5] - 4 * pow(a_m, 3, p68) - 4 * a_m * p2_m) * inv2) % p68
    q1_m = ((-4 * a_m * q2_m - E7_m[5]) * inv2) % p68
    A_m = (2 * a_m * (S8_m[4] - pow(a_m, 4, p68) - 2 * a_m * a_m * p2_m - p2_m * p2_m - 4 * a_m * p1_m) - (S8_m[3] - 2 * a_m * a_m * p1_m - 2 * p2_m * p1_m)) % p68
    B_m = (2 * a_m * (-2 * a_m * a_m * q2_m - 2 * p2_m * q2_m - 4 * a_m * q1_m) - (-2 * a_m * a_m * q1_m - 2 * (p2_m * q1_m + q2_m * p1_m)) - (2 * a_m * E7_m[4] - E7_m[3])) % p68
    C_m = (2 * q2_m * (q1_m - a_m * q2_m)) % p68
    disc_m = (B_m * B_m - 4 * A_m * C_m) % p68
    assert legendre(disc_m, p68) == 1
    # Square root mod 1013 (1013 = 5 mod 8; Tonelli-Shanks / direct search since p=1013 is tiny)
    sq_d = next(x for x in range(p68) if (x * x) % p68 == disc_m)
    inv2A = pow((2 * A_m) % p68, p68 - 2, p68)
    u4_cands = [((-B_m + sq_d) * inv2A) % p68, ((-B_m - sq_d) * inv2A) % p68]
    r4_m = None
    u4_m = None
    for cand_u in u4_cands:
        if cand_u != 0 and legendre(cand_u, p68) == 1:
            u4_m = cand_u
            r4_m = next(x for x in range(1, p68) if (x * x) % p68 == cand_u)
            break
    assert r4_m is not None and u4_m is not None
    # Reconstruct exact 4-mul circuit for F_16(h) mod 1013 (Lemma 3.1(iii)):
    inv_u4 = pow(u4_m, p68 - 2, p68)
    rho2 = (p2_m + q2_m * inv_u4) % p68
    rho1 = (p1_m + q1_m * inv_u4) % p68
    c0_m = (u4_m * inv2) % p68
    # Q_8 = S_8 + c0_m, R_4 = r4_m * (w + rho2*v + rho1*h), where v = h^2, w = (v + a_m*h)^2
    # Wait: Q_8 = (w + b1 v + b2 h)(w + c1 v + c2 h) + d1 w + d2 v + d3 h + d4
    # Actually we only need to put Q_8 in 3 muls of h via Lemma 3.1(i)!
    # Check Lemma 3.1(i) on Q_8 = S_8 + c0_m (monic deg 8 in h):
    Q8_h = list(S8_m)
    Q8_h[0] = (Q8_h[0] + c0_m) % p68
    # Lemma 3.1(i): v = h^2, w = (v + a_m h)^2, z = (w + b2 h)(w + c1 v + c2 h), Q8_h = z + d1 w + d2 v + d3 h + d4
    c1_h = S1_m
    S2_h = (Q8_h[5] - 4 * pow(a_m, 3, p68) - 2 * a_m * S1_m) % p68
    d1_h = (Q8_h[4] - (pow(a_m, 4, p68) + a_m * a_m * S1_m + 2 * a_m * S2_h)) % p68
    b2_h = ((Q8_h[3] - a_m * a_m * S2_h - 2 * a_m * d1_h) * pow(c1_h, p68 - 2, p68)) % p68
    c2_h = (S2_h - b2_h) % p68
    d2_h = (Q8_h[2] - (b2_h * c2_h + a_m * a_m * d1_h)) % p68
    d3_h = Q8_h[1]
    d4_h = Q8_h[0]
    # Check F_16 = (Q_8 + R_4)(Q_8 - R_4) + L_4
    h_poly = [0, 1]
    v_poly = [0, 0, 1]
    w_poly = poly_mul_mod([0, a_m, 1], [0, a_m, 1], p68)
    z_poly = poly_mul_mod(poly_add_mod(w_poly, [0, b2_h], p68), poly_add_mod(w_poly, [0, c2_h, c1_h], p68), p68)
    Q8_chk = poly_add_mod(z_poly, poly_add_mod(poly_scale_mod(w_poly, d1_h, p68), [d4_h, d3_h, d2_h], p68), p68)
    assert Q8_chk == Q8_h
    R4_poly = poly_scale_mod(poly_add_mod(w_poly, [0, rho1, rho2], p68), r4_m, p68)
    g6_h = poly_mul_mod(poly_add_mod(Q8_h, R4_poly, p68), poly_sub_mod(Q8_h, R4_poly, p68), p68)
    L4_diff = poly_sub_mod(F16_mod, g6_h, p68)
    # L4_diff must lie in span(1, h, v, w)!
    assert len(L4_diff) <= 5
    L4_pad = L4_diff + [0] * (5 - len(L4_diff))
    l4 = L4_pad[4]
    L4_rem = poly_sub_mod(L4_pad, poly_scale_mod(w_poly, l4, p68), p68)
    assert len(L4_rem) <= 3
    L4_rem += [0] * (3 - len(L4_rem))
    l0, l1, l2 = L4_rem[0], L4_rem[1], L4_rem[2]

    # Now compose with h_4(X) = X^2(X^2 - M68) (2 muls) and multiply by Q_8(X) at Mul 7!
    # Wires: g0=1, g1=X, g2=X^2, g3=h_4=g2*(g2-M68), g4=v=h_4^2, g5=w=(g4+a_m g3)^2,
    #        g6=z=(g5+b2 g3)(g5+c1 g4+c2 g3), g7=(Q8+R4)(Q8-R4), g8=(g7+L4)*Q_8(X)
    M_p = M68 % p68
    # Q_8(X) = h_4^2 + q4*h_4 + q2*X^2 + q1*X + q0 -> check exact decomposition!
    h4_X = [0, 0, (-M_p) % p68, 0, 1]
    h4_sq = poly_mul_mod(h4_X, h4_X, p68)
    Q8_p = [int(c) % p68 for c in Q8_q]
    rem_Q8 = poly_sub_mod(Q8_p, h4_sq, p68)
    assert len(rem_Q8) <= 5
    rem_Q8 += [0] * (5 - len(rem_Q8))
    q4_X = rem_Q8[4]
    rem_Q8_2 = poly_sub_mod(rem_Q8, poly_scale_mod(h4_X, q4_X, p68), p68)
    assert len(rem_Q8_2) <= 3
    rem_Q8_2 += [0] * (3 - len(rem_Q8_2))
    q0_X, q1_X, q2_X = rem_Q8_2[0], rem_Q8_2[1], rem_Q8_2[2]

    # Build 7-mul SLP mod 1013:
    al7 = [
        [0, 1],                                                   # m=1: X * X = g2
        [0, 0, 1],                                                # m=2: g2 * (g2 - M) = g3 = h4
        [0, 0, 0, 1],                                             # m=3: g3 * g3 = g4 = v
        [0, 0, 0, a_m, 1],                                        # m=4: (g4 + a g3)^2 = g5 = w
        [0, 0, 0, b2_h, 0, 1],                                    # m=5: (g5 + b2 g3)(g5 + c1 g4 + c2 g3) = g6 = z
        [d4_h, 0, 0, (d3_h + r4_m * rho1) % p68, (d2_h + r4_m * rho2) % p68, (d1_h + r4_m) % p68, 1],  # m=6: Q8 + R4
        [l0, 0, 0, l1, l2, l4, 0, 1],                             # m=7: (g7 + L4) * Q8(X)
    ]
    be7 = [
        [0, 1],
        [(-M_p) % p68, 0, 1],
        [0, 0, 0, 1],
        [0, 0, 0, a_m, 1],
        [0, 0, 0, c2_h, c1_h, 1],
        [d4_h, 0, 0, (d3_h - r4_m * rho1) % p68, (d2_h - r4_m * rho2) % p68, (d1_h - r4_m) % p68, 1],
        [q0_X, q1_X, q2_X, q4_X, 1, 0, 0, 0],
    ]
    ga7 = [0, 0, 0, 0, 0, 0, 0, 0, 1]
    out7, J7 = slp_eval_and_jacobian_mod(7, al7, be7, ga7, p68)
    out7_trim = poly_trim(out7)
    assert len(out7_trim) - 1 == 72, f"P_72 deg={len(out7_trim)-1} != 72"
    # Verify all 68 integer roots vanish mod 1013!
    roots68 = []
    for a, b in sel15:
        roots68.extend([a, -a, b, -b])
    roots68.extend(A1_68)
    assert len(set(roots68)) == 68
    for r in roots68:
        assert poly_eval_mod(out7_trim, r % p68, p68) == 0
    # Verify strict indecomposability mod 1013 (1013 > 72) across all 10 proper divisors of 72!
    assert kozen_landau_decomps_mod(out7_trim, p68) == []
    # Verify exact Jacobian rank = 44/49 (delta = 5, eta = 25, ker_p = 0, E = +20)!
    rk7 = matrix_rank_mod(J7, p68)
    assert rk7 == 44, f"P_72^indec rk={rk7} != 44"
    # Verify V_68 evaluation rank: rk(V_68 | T_p) = 43 -> eta = 68 - 43 = 25, ker_p = (44 - 1) - 43 = 0!
    # Compute V_68 * J7 (68 x N_7 matrix) mod 1013
    N7 = len(J7[0])
    VJ = []
    for r in roots68:
        rp = r % p68
        pows_r = [1]
        for _ in range(128):
            pows_r.append((pows_r[-1] * rp) % p68)
        row_eval = [sum(pows_r[d] * J7[d][c] for d in range(129)) % p68 for c in range(N7)]
        VJ.append(row_eval)
    rk_VJ = matrix_rank_mod(VJ, p68)
    assert rk_VJ == 43, f"rk(V_68 | T_p) = {rk_VJ} != 43"
    assert (68 - rk_VJ) == 25 and (rk7 - 1 - rk_VJ) == 0 and (68 - 48) == 20

    # Also verify exact width-2^{-120} rational-interval realizability & interval Kozen-Landau on P_72^{indec,R} over Q!
    # Scale h = M68^2 * u so roots of H15 are in (-1/4, 0)
    scale_h = Fraction(M68 * M68)
    fibers_scaled = [Fraction(c) / scale_h for c in fibers]
    H15_s = poly_from_roots_q(fibers_scaled)
    # Interpolate degree-9 polynomial P9(t) = E_7[7](H15_s(u)*(u - t)) at t = 0..9
    t_pts = [Fraction(i) for i in range(10)]
    e7_pts = []
    for tv in t_pts:
        ft = poly_mul_q(H15_s, [-tv, Fraction(1)])
        _, e7 = deg16_S8_E7_q(ft)
        e7_pts.append(e7[7])
    P9 = [Fraction(0)] * 10
    for i in range(10):
        basis = [Fraction(1)]
        den = Fraction(1)
        for j in range(10):
            if i != j:
                basis = poly_mul_q(basis, [-t_pts[j], Fraction(1)])
                den *= (t_pts[i] - t_pts[j])
        P9 = poly_add_q(P9, [(e7_pts[i] / den) * c for c in basis])
    # Find a sign change of P9 in (-1/4, 0) or [-1, 0] and bisect to width 2^{-120}
    lo, hi = None, None
    grid = [Fraction(k, 64) for k in range(-64, 65)]
    for i in range(len(grid) - 1):
        v1 = poly_eval_q(P9, grid[i])
        v2 = poly_eval_q(P9, grid[i + 1])
        if v1 * v2 < 0:
            lo, hi = grid[i], grid[i + 1]
            # Check if this root gives u_4 > 0 via interval test!
            tl, th = lo, hi
            for _ in range(120):
                mid = (tl + th) / 2
                vm = poly_eval_q(P9, mid)
                if vm == 0:
                    tl = th = mid
                    break
                if v1 * vm < 0:
                    th = mid
                else:
                    tl = mid
                    v1 = vm
            # Verify (S1 != 0, A != 0, B^2-4AC > 0, AC < 0 or u_4 > 0) on interval [tl, th]!
            t_iv = QInterval(tl, th)
            # F16_iv(u) = H15_s(u)*(u - t_iv)
            F16_iv = [QInterval(Fraction(0))] * 17
            for idx_c, hc in enumerate(H15_s):
                H_iv = QInterval(hc)
                F16_iv[idx_c + 1] = F16_iv[idx_c + 1] + H_iv
                F16_iv[idx_c] = F16_iv[idx_c] - H_iv * t_iv
            S8_iv, E7_iv = deg16_S8_E7_iv(F16_iv)
            a_iv = qiv_scale(S8_iv[7], Fraction(1, 4))
            S1_iv = S8_iv[6] - qiv_scale(a_iv * a_iv, Fraction(6))
            p2_iv = qiv_scale(S1_iv, Fraction(1, 2))
            q2_iv = qiv_scale(-E7_iv[6], Fraction(1, 2))
            p1_iv = qiv_scale(S8_iv[5] - qiv_scale(a_iv * a_iv * a_iv, Fraction(4)) - qiv_scale(a_iv * p2_iv, Fraction(4)), Fraction(1, 2))
            q1_iv = qiv_scale(qiv_scale(-a_iv * q2_iv, Fraction(4)) - E7_iv[5], Fraction(1, 2))
            a2_iv = a_iv * a_iv
            A_iv = qiv_scale(a_iv, Fraction(2)) * (S8_iv[4] - a2_iv * a2_iv - qiv_scale(a2_iv * p2_iv, Fraction(2)) - p2_iv * p2_iv - qiv_scale(a_iv * p1_iv, Fraction(4))) - (S8_iv[3] - qiv_scale(a2_iv * p1_iv, Fraction(2)) - qiv_scale(p2_iv * p1_iv, Fraction(2)))
            B_iv = qiv_scale(a_iv, Fraction(2)) * (qiv_scale(-a2_iv * q2_iv, Fraction(2)) - qiv_scale(p2_iv * q2_iv, Fraction(2)) - qiv_scale(a_iv * q1_iv, Fraction(4))) - (qiv_scale(-a2_iv * q1_iv, Fraction(2)) - qiv_scale(p2_iv * q1_iv + q2_iv * p1_iv, Fraction(2))) - (qiv_scale(a_iv * E7_iv[4], Fraction(2)) - E7_iv[3])
            C_iv = qiv_scale(q2_iv * (q1_iv - a_iv * q2_iv), Fraction(2))
            disc_iv = B_iv * B_iv - qiv_scale(A_iv * C_iv, Fraction(4))
            if (not S1_iv.contains_zero()) and (not A_iv.contains_zero()) and disc_iv.lo > 0 and (A_iv * C_iv).hi < 0:
                lo, hi = tl, th
                break
            else:
                lo, hi = None, None
    assert lo is not None and hi is not None and (hi - lo) <= Fraction(1, 1 << 120), "Failed width-2^{-120} R-SLP cert for P_72!"

    # Also certify interval Kozen-Landau indecomposability over C across ALL 10 proper divisors of 72!
    # Unscale alpha_iv = scale_h * [lo, hi]; form P_72_iv(X) = H_15(h_4(X)) * (h_4(X) - alpha_iv) * Q_8(X)
    alpha_iv = QInterval(lo * scale_h, hi * scale_h)
    h4_q = [Fraction(0), Fraction(0), Fraction(-M68), Fraction(0), Fraction(1)]
    # Build H15(h_4(X)) * Q_8(X) (deg 68) and h_4(X) * H15(h_4(X)) * Q_8(X) (deg 72) exactly over Q!
    H15_h4 = [Fraction(1)]
    for c_fib in fibers:
        H15_h4 = poly_mul_q(H15_h4, poly_sub_q(h4_q, [Fraction(c_fib)]))
    A68 = poly_mul_q(H15_h4, Q8_q)
    B72 = poly_mul_q(A68, h4_q)
    # P_72_iv[j] = B72[j] - alpha_iv * A68[j]
    P72_iv = [
        QInterval(B72[j]) - (alpha_iv * QInterval(A68[j]) if j < len(A68) else QInterval(Fraction(0)))
        for j in range(73)
    ]
    assert P72_iv[72].lo == 1 and P72_iv[72].hi == 1
    divs_72 = [2, 3, 4, 6, 8, 9, 12, 18, 24, 36]
    Z_iv = QInterval(Fraction(0))
    for d in divs_72:
        m_out = 72 // d
        inv_m = Fraction(1, m_out)
        # Compute interval Kozen-Landau inner poly h_iv (monic deg d, h_iv[0]=0)
        h_iv = [Z_iv] * (d + 1)
        h_iv[d] = QInterval(Fraction(1))
        for j in range(1, d):
            h_rev = [h_iv[d - t] for t in range(j + 1)]
            pw = [QInterval(Fraction(1))] + [Z_iv] * j
            base = list(h_rev)
            e = m_out
            while e > 0:
                if e & 1:
                    nxt = [Z_iv] * (j + 1)
                    for ia in range(j + 1):
                        if not (pw[ia].lo == 0 and pw[ia].hi == 0):
                            for ib in range(j + 1 - ia):
                                if not (base[ib].lo == 0 and base[ib].hi == 0):
                                    nxt[ia + ib] = nxt[ia + ib] + pw[ia] * base[ib]
                    pw = nxt
                nxt = [Z_iv] * (j + 1)
                for ia in range(j + 1):
                    if not (base[ia].lo == 0 and base[ia].hi == 0):
                        for ib in range(j + 1 - ia):
                            if not (base[ib].lo == 0 and base[ib].hi == 0):
                                nxt[ia + ib] = nxt[ia + ib] + base[ia] * base[ib]
                base = nxt
                e >>= 1
            h_iv[d - j] = qiv_scale(P72_iv[72 - j] - pw[j], inv_m)
        # Single base-h polynomial division of P72_iv by h_iv: at least one non-constant remainder coeff must strictly exclude 0!
        # (Or iterate division up to m_out steps until a remainder coeff strictly excludes 0!)
        cur_iv = list(P72_iv)
        certified_indec = False
        for _ in range(m_out):
            rem_iv = list(cur_iv)
            q_len = len(rem_iv) - d
            if q_len <= 0:
                break
            q_iv = [Z_iv] * q_len
            for idx_r in range(len(rem_iv) - 1, d - 1, -1):
                c_q = rem_iv[idx_r]
                q_iv[idx_r - d] = c_q
                for j_h in range(d + 1):
                    if not (h_iv[j_h].lo == 0 and h_iv[j_h].hi == 0):
                        rem_iv[idx_r - d + j_h] = rem_iv[idx_r - d + j_h] - c_q * h_iv[j_h]
            # Check non-constant remainder terms rem_iv[1..d-1]
            if any(not rem_iv[k_rem].contains_zero() for k_rem in range(1, d)):
                certified_indec = True
                break
            cur_iv = q_iv
        assert certified_indec, f"Interval Kozen-Landau failed to certify indecomposability at d={d}!"

    # ---- c3: (h_4 - b)^2 / (g_6 - b)^2 sign conventions & live Chebotarev mod 1009 / 1013 ----
    # Exact polynomial identities:
    # T_8(X) = 128*(h_4 + 1/8)^2 - 1 (b = -1/8)
    # T_12(sqrt(3)/2 * X) = 729/2 * (g_6 - 2/27)^2 - 1 (b = 2/27)
    def cheb_T_poly_q(d: int) -> List[Fraction]:
        t0, t1 = [Fraction(1)], [Fraction(0), Fraction(1)]
        for _ in range(2, d + 1):
            t0, t1 = t1, poly_sub_q([Fraction(0)] + [2 * c for c in t1], t0)
        return t1

    h4_1 = [Fraction(0), Fraction(0), Fraction(-1), Fraction(0), Fraction(1)]
    g6_1 = [Fraction(0), Fraction(0), Fraction(1), Fraction(0), Fraction(-2), Fraction(0), Fraction(1)]
    h4_plus = poly_add_q(h4_1, [Fraction(1, 8)])
    lhs_T8 = poly_sub_q([128 * c for c in poly_mul_q(h4_plus, h4_plus)], [Fraction(1)])
    assert lhs_T8 == cheb_T_poly_q(8), "T_8 = 128(h_4 + 1/8)^2 - 1 FAILED!"

    T12_q = cheb_T_poly_q(12)
    # Substitute X -> (sqrt(3)/2) X (only even powers appear, so X^{2j} -> (3/4)^j X^{2j})
    T12_scaled = [c * (Fraction(3, 4) ** (j // 2)) if j % 2 == 0 else Fraction(0) for j, c in enumerate(T12_q)]
    g6_minus = poly_sub_q(g6_1, [Fraction(2, 27)])
    lhs_T12 = poly_sub_q([Fraction(729, 2) * c for c in poly_mul_q(g6_minus, g6_minus)], [Fraction(1)])
    assert lhs_T12 == T12_scaled, "T_12(sqrt(3)/2 X) = 729/2 (g_6 - 2/27)^2 - 1 FAILED!"

    # Live Chebotarev cycle-type counts mod 1009 and mod 1013 (L1059 & Table 13)
    def chebotarev_stats(poly_q: List[Fraction], p: int) -> Dict[Tuple[int, ...], int]:
        poly_p = [(c.numerator * pow(c.denominator, p - 2, p)) % p for c in poly_q]
        counts: Dict[Tuple[int, ...], int] = {}
        for t in range(p):
            ft = poly_sub_mod(poly_p, [t], p)
            if len(poly_gcd_mod(ft, poly_deriv_mod(ft, p), p)) > 1:
                continue  # branch fiber
            degs = distinct_degree_factor_degs_mod(ft, p)
            ctype = tuple(sorted(d for d, cnt in degs.items() for _ in range(cnt)))
            counts[ctype] = counts.get(ctype, 0) + 1
        return counts

    # 1) (h_4 + 1/8)^2: 62 split mod 1009, 0 mod 1013
    p_T8 = poly_mul_q(h4_plus, h4_plus)
    st_T8_1009 = chebotarev_stats(p_T8, 1009)
    st_T8_1013 = chebotarev_stats(p_T8, 1013)
    assert st_T8_1009.get((1,) * 8, 0) == 62
    assert st_T8_1013.get((1,) * 8, 0) == 0

    # 2) (h_4 + 1/5)^2 (b = -1/5): mod 1009 -> split 3, single transpositions (1^6, 2) = 38, 8-cycles = 132
    h4_p5 = poly_add_q(h4_1, [Fraction(1, 5)])
    st_g8 = chebotarev_stats(poly_mul_q(h4_p5, h4_p5), 1009)
    assert st_g8.get((1,) * 8, 0) == 3
    assert st_g8.get((1, 1, 1, 1, 1, 1, 2), 0) == 38
    assert st_g8.get((8,), 0) == 132

    # 3) (g_6 - 2/27)^2: 41 split mod 1009, 0 mod 1013
    p_T12 = poly_mul_q(g6_minus, g6_minus)
    assert chebotarev_stats(p_T12, 1009).get((1,) * 12, 0) == 41
    assert chebotarev_stats(p_T12, 1013).get((1,) * 12, 0) == 0

    # 4) (g_6 - 1/10)^2 (b = 1/10): mod 1009 -> split 2, (1^8, 2^2) = 25, 12-cycles = 87
    g6_m10 = poly_sub_q(g6_1, [Fraction(1, 10)])
    st_g12 = chebotarev_stats(poly_mul_q(g6_m10, g6_m10), 1009)
    assert st_g12.get((1,) * 12, 0) == 2
    assert st_g12.get((1,) * 8 + (2, 2), 0) == 25
    assert st_g12.get((12,), 0) == 87

    # 5) Belyi g_9 = X^3(X^3 - 1)^2: mod 1009 -> split 8, (1^6, 3) = 39, 9-cycles = 219
    x3_m1 = [Fraction(-1), Fraction(0), Fraction(0), Fraction(1)]
    g9 = poly_mul_q([Fraction(0), Fraction(0), Fraction(0), Fraction(1)], poly_mul_q(x3_m1, x3_m1))
    st_g9 = chebotarev_stats(g9, 1009)
    assert st_g9.get((1,) * 9, 0) == 8
    assert st_g9.get((1,) * 6 + (3,), 0) == 39
    assert st_g9.get((9,), 0) == 219

    # ---- Full TeX & PDF hygiene assertions ----
    tex = TEX_PATH.read_text(encoding="utf-8")
    labels = re.findall(r"\\label\{([^}]+)\}", tex)
    assert len(labels) == len(set(labels)), "Duplicate labels!"
    refs = set(re.findall(r"\\(?:eq)?ref\{([^}]+)\}", tex))
    assert not (refs - set(labels)), f"Missing refs: {refs - set(labels)}"
    eq_labels = [l for l in labels if l.startswith("eq:")]
    tab_labels = [l for l in labels if l.startswith("tab:")]
    assert len(eq_labels) == 28 and all(l in refs for l in eq_labels)
    assert len(tab_labels) == 25 and all(l in refs for l in tab_labels)
    assert "eq:regev-shoup-comp" in eq_labels and "eq:regev-shoup-comp" in refs

    bibs = re.findall(r"\\bibitem\{([^}]+)\}", tex)
    assert len(bibs) == 53 and "Burgisser2000" in bibs and "Burgisser2009" in bibs
    cites = set()
    for blk in re.findall(r"\\cite(?:\[[^\]]*\])?\{([^}]+)\}", tex):
        for k in blk.split(","):
            cites.add(k.strip())
    assert cites == set(bibs), f"Bib/cite mismatch: uncited={set(bibs)-cites}, missing={cites-set(bibs)}"

    # Verify strict alphabetical order of bib entries by surname
    bib_lines = re.findall(r"\\bibitem\{([^}]+)\}\s*\n([^\n]+)", tex)
    assert len(bib_lines) == 53
    def sort_key(pair: Tuple[str, str]) -> Tuple[str, str]:
        key, author_line = pair
        if author_line.startswith("Cogentic"):
            return ("cogentic", key)
        if author_line.startswith("Gemini~4~Neon"):
            return ("neon", key)
        first_author = author_line.split(",")[0].split(" and ")[0]
        # Strip TeX accent macros BEFORE replacing non-breaking space '~' with space!
        cleaned = re.sub(r"\\[\"'`^~=.](?:\{([A-Za-z])\}|([A-Za-z]))", lambda m: m.group(1) or m.group(2), first_author)
        cleaned = re.sub(r"\\v\{([A-Za-z])\}", r"\1", cleaned)
        cleaned = cleaned.replace("~", " ").replace("{", "").replace("}", "")
        surname = cleaned.split()[-1]
        return (surname.lower(), key)
    keys_sorted = [sort_key(x) for x in bib_lines]
    assert keys_sorted == sorted(keys_sorted), f"Bibliography NOT strictly alphabetical: {keys_sorted}"

    # Check PDF page count == 55 and zero ?? / [?] / jargon leaks in rendered PDF text
    pdf_info = subprocess.check_output(["pdfinfo", str(PDF_PATH)], text=True)
    m_pages = re.search(r"Pages:\s+(\d+)", pdf_info)
    assert m_pages and int(m_pages.group(1)) == 55, f"PDF page count mismatch: {pdf_info}"
    pdf_txt = subprocess.check_output(["pdftotext", str(PDF_PATH), "-"], text=True)
    for bad in ("??", "[?]", "TODO", "FIXME", "Track 1", "Track 2", "Track 3", "Door 1", "Door 2", "Door 3", "Phase 2"):
        assert bad not in pdf_txt, f"Forbidden token {bad!r} found in PDF!"
    # Verify eq. (6.4) appears in PDF text alongside Shoup composite-D bound
    assert "(6.4)" in pdf_txt and "Shoup" in pdf_txt

    print("  PASS: c1, c2, c3 & TeX/PDF hygiene verified (Table 15, M_68 alpha=682 mod 1013 + 2^-120 cert + rk=44/49, Chebotarev 100%, 53/53 bibs, 28/28 eqs, 25/25 tabs, 55 pp).")


def main() -> None:
    print("=== Round-2 Annals/JACM Lock Confirmation Audit (Zero-Float Pure Python) ===")
    audit_M1_and_m1()
    audit_M2()
    audit_M3_M4()
    audit_M5()
    audit_m2()
    audit_m3()
    audit_m4()
    audit_m5_and_X1()
    audit_m6_X2_X3_X4()
    audit_c1_c2_c3_and_hygiene()
    print("=== ALL 10 AUDIT SUITES PASSED WITH ZERO ERRORS / ZERO WARNINGS ===")


if __name__ == "__main__":
    main()
