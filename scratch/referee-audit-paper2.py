#!/usr/bin/env python3
"""
Adversarial Referee Audit Stress-Test Suite for Paper #2:
  "Unconditional, Effective, Almost-All Deterministic L_D[1/2] Class-Group
   {2,3,5}-Sylow Structure and Sharp F_q-Rank Obstructions"

Standalone verification script (does NOT modify any manuscript or existing files).
Tests every critical edge case omitted from the authors' own verification scripts:

  AUDIT 1: Even fundamental discriminants -D = -4m (m = 1, 2 mod 4 squarefree):
           - Density of D^-_odd, D^-_even, D^-, and 8/pi^2 progression density
           - Exact form composition, reduction, prime forms, and y_x = x^2 + m
             relations WITH ramified doubling sigma_D(y_x) in {1, 2}
           - Exact CRT involution x -> -x and v_r(y_x) <= 1 for all r | D (incl. r=2)
           - Exact Lemma 2.1 local root differences rho_y(r^j) - rho_y(r^{j-1})
             across ALL 4 ramification/parity cases & Dirichlet series E_d(s)
           - Exact algebraic check of line 455 (+p^{-3*alpha} omission)
           - Truncated Euler product h_tilde_Y(-4m) accuracy & RMS decay on even -D

  AUDIT 2: Higher-rank AND higher-exponent q-Sylow saturation (q in {2, 3, 5}):
           - Live odd & even discriminants with non-cyclic / higher-exponent Sylows:
             Cl[2^inf] = Z/4 x Z/2, (Z/2)^3; Cl[3^inf] = (Z/3)^2, Z/9; Cl[5^inf] = Z/25
           - Non-split sublattice extensions 0 -> K[q^inf] -> A[q^inf] -> Cl[q^inf] -> 0
             with q^2, q^3 | I and q^2 | h(-D) simultaneously
           - Exact SNF invariant-factor recovery (isomorphism, not merely v_q(h))
           - Exact termination round count == exponent(K[q^inf]) <= log_q(I)
           - Re-verification of Table 2 Panel A mixed-scale row on D = 3471

  AUDIT 3: Theorem 1.2 (Euler-product ranges, Range 2/3 bug at Y = X^{1/4},
           repaired parameters) and Proposition 3.3 (genus character identity on
           both odd and even fundamental discriminants, beneficial Siegel-zero sign)

  AUDIT 4: Theorem 1.3 (No-Low-Weight-Kernel) on composite odd & even discriminants:
           - Exact equality ker_{F_q}(R_pruned) == ker_{F_q}(R_pruned^split) for odd q
           - Contrast at q = 2 on even -D = -4m (where sigma_D(y_x) = 2 kills half
             of all rows mod 2 in R_pruned, justifying R_pruned^split at q = 2)
           - Co-occurrence inequality & W(supp(v)) >= 1/65 check

  AUDIT 5: Theorem 1.4 (F_p* DLP Transfer):
           - Explicit deterministic RSW93-style small-bias set on arbitrary Z/(p-1)Z
             WITHOUT factoring p-1 (both safe primes and composite-order primes),
             exact FFT bias check + exact multiplicative Parseval verification
           - Cyclic q-saturation when v_q(p-1) >= 3 (higher prime powers q^e | p-1)
             with non-split q^3 | I' + spurious prime killing + exact Q-DLP equivalence

  AUDIT 6: Theorem 1.5 (Obstructions):
           - Live demonstration of the q=2 density bug in R^{(F_2)}(D) on even -D = -4m
             when filtered on doubled R_pruned (row fraction ~ 0.75, NOT 0.50!),
             vs odd q in {3, 5} (row fraction ~ 1/q) and undoubled q=2 fix (~ 0.50)
           - Universal norm lower bound prod p^{|r_p|} >= D/4 on even -D = -4m
           - Hafner-McCurley smooth-A boundary: A < sqrt(D)/2 (100% already reduced)
             vs explicit non-reduced forms in (sqrt(D)/2, sqrt(D/3))
           - Unused bibliography check in the manuscript .tex
"""

from __future__ import annotations

import itertools
import math
import os
import re
import sys
import time
from collections import Counter
from math import gcd, isqrt

import numpy as np


# ---------------------------------------------------------------------------
# Basic arithmetic & exact group utilities
# ---------------------------------------------------------------------------

def sieve_primes(limit: int) -> list[int]:
    if limit < 2:
        return []
    is_p = bytearray(b"\x01") * (limit + 1)
    is_p[0] = is_p[1] = 0
    for i in range(2, isqrt(limit) + 1):
        if is_p[i]:
            is_p[i * i : limit + 1 : i] = b"\x00" * ((limit - i * i) // i + 1)
    return [i for i in range(2, limit + 1) if is_p[i]]


def is_squarefree(n: int) -> bool:
    if n <= 0 or n % 4 == 0:
        return False
    d = 3
    while d * d <= n:
        if n % (d * d) == 0:
            return False
        d += 2
    return True


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    if n in (2, 3):
        return True
    if n % 2 == 0 or n % 3 == 0:
        return False
    d = 5
    while d * d <= n:
        if n % d == 0 or n % (d + 2) == 0:
            return False
        d += 6
    return True


def is_fund_neg_disc(D: int) -> bool:
    """Return True iff -D < 0 is a negative fundamental discriminant."""
    if D <= 0:
        return False
    if D % 4 == 3:
        return is_squarefree(D)
    if D % 4 == 0:
        m = D // 4
        return (m % 4 in (1, 2)) and is_squarefree(m)
    return False


def egcd(a: int, b: int) -> tuple[int, int, int]:
    x0, x1, y0, y1 = 1, 0, 0, 1
    while b != 0:
        q, a, b = a // b, b, a % b
        x0, x1 = x1, x0 - q * x1
        y0, y1 = y1, y0 - q * y1
    if a < 0:
        return -a, -x0, -y0
    return a, x0, y0


def kronecker(a: int, n: int) -> int:
    if n == 0:
        return 1 if abs(a) == 1 else 0
    if n == 1:
        return 1
    if a == 0:
        return 0
    s = 1
    v2 = 0
    while (n & 1) == 0:
        n >>= 1
        v2 += 1
    if v2 > 0:
        if (a & 1) == 0:
            return 0
        if v2 & 1:
            r = a & 7
            if r == 3 or r == 5:
                s = -s
    if n == 1:
        return s
    a %= n
    while a != 0:
        while (a & 1) == 0:
            a >>= 1
            r = n & 7
            if r == 3 or r == 5:
                s = -s
        a, n = n, a
        if (a & 3) == 3 and (n & 3) == 3:
            s = -s
        a %= n
    return s if n == 1 else 0


def tonelli_shanks(n: int, p: int) -> int:
    n %= p
    if n == 0:
        return 0
    if p == 2:
        return n
    if p % 4 == 3:
        return pow(n, (p + 1) // 4, p)
    q = p - 1
    s = 0
    while (q & 1) == 0:
        q >>= 1
        s += 1
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1:
        z += 1
    m = s
    c = pow(z, q, p)
    t = pow(n, q, p)
    r = pow(n, (q + 1) // 2, p)
    while t != 1:
        i = 1
        tmp = (t * t) % p
        while tmp != 1:
            tmp = (tmp * tmp) % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m = i
        c = (b * b) % p
        t = (t * c) % p
        r = (r * b) % p
    return r


def v_p(n: int, p: int) -> int:
    c = 0
    while n > 0 and n % p == 0:
        n //= p
        c += 1
    return c


def factor_over_base(n: int, primes: list[int]) -> list[int] | None:
    exps = [0] * len(primes)
    rem = n
    for idx, p in enumerate(primes):
        if rem == 1:
            break
        if p * p > rem:
            break
        while rem % p == 0:
            rem //= p
            exps[idx] += 1
    if rem == 1:
        return exps
    if primes and rem <= primes[-1]:
        lo, hi = 0, len(primes) - 1
        while lo <= hi:
            mid = (lo + hi) // 2
            if primes[mid] == rem:
                exps[mid] += 1
                return exps
            elif primes[mid] < rem:
                lo = mid + 1
            else:
                hi = mid - 1
    return None


def prime_factors(n: int) -> list[int]:
    facs = []
    d = 2
    while d * d <= n:
        if n % d == 0:
            facs.append(d)
            while n % d == 0:
                n //= d
        d += 1 if d == 2 else 2
    if n > 1:
        facs.append(n)
    return facs


# ---------------------------------------------------------------------------
# Binary quadratic forms for BOTH odd AND even negative fundamental -D
# ---------------------------------------------------------------------------

def reduce_form(a: int, b: int, c: int) -> tuple[int, int, int]:
    while True:
        if a > c:
            a, c = c, a
            b = -b
        if -a < b <= a:
            if a == c and b < 0:
                b = -b
            return (a, b, c)
        q = (a - b) // (2 * a)
        if b + 2 * q * a <= -a:
            q += 1
        elif b + 2 * q * a > a:
            q -= 1
        c = c + q * b + q * q * a
        b = b + 2 * q * a


def id_form_of(Delta: int) -> tuple[int, int, int]:
    if Delta % 4 == 0:
        return reduce_form(1, 0, (-Delta) // 4)
    return reduce_form(1, 1, (1 - Delta) // 4)


def inv_form(f: tuple[int, int, int]) -> tuple[int, int, int]:
    a, b, c = f
    if a == c or b == a:
        return (a, b, c)
    return (a, -b, c)


def compose_forms(
    f1: tuple[int, int, int], f2: tuple[int, int, int], Delta: int
) -> tuple[int, int, int]:
    a1, b1, c1 = f1
    a2, b2, c2 = f2
    s = (b1 + b2) // 2
    n = (b1 - b2) // 2
    d1, u, _ = egcd(a1, a2)
    d, u2, w = egcd(d1, s)
    v1 = u2 * u
    a1p = a1 // d
    a2p = a2 // d
    a3 = a1p * a2p
    k = (v1 * n + w * c1) % a2p
    b3 = (b1 - 2 * a1p * k) % (2 * a3)
    if b3 > a3:
        b3 -= 2 * a3
    c3 = (b3 * b3 - Delta) // (4 * a3)
    assert b3 * b3 - 4 * a3 * c3 == Delta
    return reduce_form(a3, b3, c3)


def pow_form(f: tuple[int, int, int], exp: int, Delta: int) -> tuple[int, int, int]:
    if exp == 0:
        return id_form_of(Delta)
    if exp < 0:
        f = inv_form(f)
        exp = -exp
    res = id_form_of(Delta)
    base = f
    while exp > 0:
        if exp & 1:
            res = compose_forms(res, base, Delta)
        exp >>= 1
        if exp > 0:
            base = compose_forms(base, base, Delta)
    return res


def eval_form_vector(
    pforms: list[tuple[int, int, int]], vec: list[int], Delta: int
) -> tuple[int, int, int]:
    acc = id_form_of(Delta)
    for pf, e in zip(pforms, vec):
        if e != 0:
            acc = compose_forms(acc, pow_form(pf, e, Delta), Delta)
    return acc


def all_reduced_forms(D: int) -> list[tuple[int, int, int]]:
    """Works for BOTH odd (-D = 1 mod 4) AND even (-D = -4m) discriminants!"""
    Delta = -D
    forms = []
    amax = isqrt(D // 3)
    parity = D & 1
    for a in range(1, amax + 1):
        for b in range(-a + 1, a + 1):
            if (b & 1) != parity:
                continue
            num = b * b + D
            if num % (4 * a) != 0:
                continue
            c = num // (4 * a)
            if c < a:
                continue
            if a == c and b < 0:
                continue
            if gcd(gcd(a, abs(b)), c) == 1:
                forms.append((a, b, c))
    return forms


def prime_form_general(p: int, D: int) -> tuple[tuple[int, int, int], int]:
    """
    Canonical reduced prime form and root b_p for split prime p with (-D/p) = +1.
    Handles BOTH odd (-D = 1 mod 4) AND even (-D = -4m) discriminants!
    - Odd D: b_p in {1, 3, ..., p-2} odd (b_2 = 1), form (p, b_p, (b_p^2 + D)/(4p)).
    - Even D = 4m: p is odd, b_p in {1, ..., (p-1)/2} with b_p^2 == -m (mod p),
      form (p, 2*b_p, (b_p^2 + m)/p).
    """
    Delta = -D
    assert kronecker(Delta, p) == 1
    if D % 4 == 3:
        if p == 2:
            assert D % 8 == 7
            bp = 1
        else:
            r = tonelli_shanks(Delta % p, p)
            if (r & 1) == 0:
                r = p - r
            bp = r
        c = (bp * bp + D) // (4 * p)
        return reduce_form(p, bp, c), bp
    else:
        assert D % 4 == 0 and p > 2
        m = D // 4
        r = tonelli_shanks((-m) % p, p)
        if r > p // 2:
            r = p - r
        bp = r
        b_form = 2 * bp
        c = (bp * bp + m) // p
        assert b_form * b_form - 4 * p * c == Delta
        return reduce_form(p, b_form, c), bp


def exact_sylow_structure(forms: list[tuple[int, int, int]], Delta: int, q: int) -> list[int]:
    """
    Exact invariant factors (elementary divisors [q^{e_1}, ..., q^{e_k}] sorted ascending)
    of Cl(Delta)[q^infty] computed directly from the group table of all reduced forms.
    """
    h = len(forms)
    e = v_p(h, q)
    if e == 0:
        return []
    m = h // (q ** e)
    idf = id_form_of(Delta)
    # Elements of the q-Sylow subgroup are {f^m : f in Cl(Delta)}
    sylow = list({pow_form(f, m, Delta) for f in forms})
    assert len(sylow) == q ** e
    # Count elements killed by q^k for k = 0, 1, ..., e
    # |P[q^k]| = q^{sum_i min(e_i, k)}, so rank(q^{k-1} P / q^k P) = log_q(|P[q^k]| / |P[q^{k-1}]|)
    counts = []
    for k in range(e + 1):
        qk = q ** k
        cnt = sum(1 for g in sylow if pow_form(g, qk, Delta) == idf)
        counts.append(round(math.log(cnt, q)))
    # counts[k] = #{i : e_i >= 1} + ... ; delta_k = counts[k] - counts[k-1] = #{i : e_i >= k}
    deltas = [counts[k] - counts[k - 1] for k in range(1, e + 1)]
    # Reconstruct exponents e_i
    exps = []
    for k in range(1, e + 1):
        nxt = deltas[k] if k < e else 0
        for _ in range(deltas[k - 1] - nxt):
            exps.append(q ** k)
    assert math.prod(exps) == q ** e
    return sorted(exps)


def harvest_cl_relations_general(
    D: int,
    fb_split: list[int],
    bp_map: dict[int, int],
    B: int,
    L: int,
    include_ramified: bool = True,
) -> tuple[list[list[int]], list[list[int]], list[int], list[int]]:
    """
    Harvest BOTH:
      - exact Cl(-D) rows (with ramified doubling sigma_D(y_x) in {1, 2} per eq. (302))
      - undoubled split rows R^split (sigma_D = 1)
    Works for BOTH odd D = 3 mod 4 AND even D = 4m (m = 1, 2 mod 4).
    """
    ram_primes = [r for r in prime_factors(D) if r <= B]
    all_fb = sorted(set(fb_split) | set(ram_primes))
    split_pos = {p: i for i, p in enumerate(fb_split)}
    M = len(fb_split)
    is_odd = (D % 4 == 3)
    c0 = (1 + D) // 4 if is_odd else D // 4

    rows_doubled = []
    rows_split = []
    sigmas = []
    xs = []

    for x in range(L):
        yx = (x * x + x + c0) if is_odd else (x * x + c0)
        exps_all = factor_over_base(yx, all_fb)
        if exps_all is None:
            continue
        has_ram = False
        row_sp = [0] * M
        for p, e in zip(all_fb, exps_all):
            if e == 0:
                continue
            if p not in split_pos:
                # Must be ramified prime dividing D! Verify v_r(y_x) == 1 ALWAYS!
                assert D % p == 0 and e == 1, f"Ramified prime {p} has v_p={e} != 1 for D={D}, x={x}"
                has_ram = True
                continue
            idx = split_pos[p]
            if is_odd:
                if p == 2:
                    tau = 1 if (x & 1) == 0 else -1
                else:
                    tau = 1 if ((2 * x + 1) % p) == bp_map[p] else -1
            else:
                tau = 1 if (x % p) == bp_map[p] else -1
            row_sp[idx] = tau * e
        if has_ram and not include_ramified:
            continue
        sigma = 2 if has_ram else 1
        rows_split.append(row_sp)
        rows_doubled.append([sigma * v for v in row_sp])
        sigmas.append(sigma)
        xs.append(x)
    return rows_doubled, rows_split, sigmas, xs


# ---------------------------------------------------------------------------
# Exact HNF, SNF (for exact q-Sylow structure), F_q linear algebra, MultiDimBSGS
# ---------------------------------------------------------------------------

def hnf_basis(rows: list[list[int]], ncols: int) -> tuple[int, list[list[int]], int]:
    basis: dict[int, list[int]] = {}
    for raw_row in rows:
        row = list(raw_row)
        for col in range(ncols):
            val = row[col]
            if val == 0:
                continue
            if col not in basis:
                if val < 0:
                    row = [-x for x in row]
                basis[col] = row
                break
            brow = basis[col]
            bval = brow[col]
            if val % bval == 0:
                q = val // bval
                for j in range(col, ncols):
                    row[j] -= q * brow[j]
            else:
                g, u, v = egcd(bval, val)
                c1 = val // g
                c2 = bval // g
                new_brow = [0] * col + [u * brow[j] + v * row[j] for j in range(col, ncols)]
                new_row = [0] * col + [-c1 * brow[j] + c2 * row[j] for j in range(col, ncols)]
                basis[col] = new_brow
                row = new_row
    rk = len(basis)
    if rk < ncols:
        return rk, [basis[c] for c in sorted(basis.keys())], 0
    B = [list(basis[c]) for c in range(ncols)]
    for j in range(ncols - 1, 0, -1):
        piv = B[j][j]
        for i in range(j):
            q = B[i][j] // piv
            if q != 0:
                for k in range(j, ncols):
                    B[i][k] -= q * B[j][k]
    det = 1
    for j in range(ncols):
        det *= B[j][j]
    return rk, B, det


def snf_q_sylow_invariants(B: list[list[int]], q: int) -> list[int]:
    """
    Compute exact elementary divisors [q^{e_1}, ..., q^{e_k}] of (Z^M / Z^M B)[q^infty]
    by exact Smith Normal Form over Z / q^E Z (where q^E || det(B)).
    """
    M = len(B)
    det = 1
    for j in range(M):
        det *= B[j][j]
    E = v_p(det, q)
    if E == 0:
        return []
    mod = q ** (E + 1)
    A = [[B[i][j] % mod for j in range(M)] for i in range(M)]
    divs = []
    for k in range(M):
        # Find entry with minimal q-adic valuation in submatrix A[k:, k:]
        best_v = E + 2
        best_pos = None
        for i in range(k, M):
            for j in range(k, M):
                val = A[i][j] % mod
                if val == 0:
                    continue
                vv = v_p(val, q)
                if vv < best_v:
                    best_v = vv
                    best_pos = (i, j)
        if best_pos is None or best_v >= E + 1:
            break
        pi, pj = best_pos
        A[k], A[pi] = A[pi], A[k]
        for i in range(M):
            A[i][k], A[i][pj] = A[i][pj], A[i][k]
        # Scale row k by unit inverse so A[k][k] = q^{best_v} mod q^{E+1}
        piv = A[k][k] % mod
        unit = piv // (q ** best_v)
        inv_u = pow(unit, -1, mod)
        for j in range(k, M):
            A[k][j] = (A[k][j] * inv_u) % mod
        assert A[k][k] == q ** best_v
        # Eliminate row k and col k
        for i in range(k + 1, M):
            if A[i][k] != 0:
                factor = A[i][k] // A[k][k]
                for j in range(k, M):
                    A[i][j] = (A[i][j] - factor * A[k][j]) % mod
        for j in range(k + 1, M):
            if A[k][j] != 0:
                factor = A[k][j] // A[k][k]
                for i in range(k, M):
                    A[i][j] = (A[i][j] - factor * A[i][k]) % mod
        if best_v > 0:
            divs.append(q ** best_v)
    assert math.prod(divs) == q ** E
    return sorted(divs)


def rank_mod_q(rows: list[list[int]], ncols: int, q: int) -> int:
    pivots: dict[int, list[int]] = {}
    for raw_row in rows:
        row = [x % q for x in raw_row]
        for col in range(ncols):
            val = row[col]
            if val == 0:
                continue
            if col not in pivots:
                inv = pow(val, q - 2, q)
                pivots[col] = [(x * inv) % q for x in row]
                break
            prow = pivots[col]
            for j in range(col, ncols):
                row[j] = (row[j] - val * prow[j]) % q
    return len(pivots)


def right_kernel_mod_q(mat: list[list[int]], ncols: int, q: int) -> list[list[int]]:
    rref_rows: list[list[int]] = []
    pivot_cols: list[int] = []
    for raw_row in mat:
        row = [x % q for x in raw_row]
        for pcol, prow in zip(pivot_cols, rref_rows):
            f = row[pcol]
            if f != 0:
                for j in range(pcol, ncols):
                    row[j] = (row[j] - f * prow[j]) % q
        lead = -1
        for j in range(ncols):
            if row[j] != 0:
                lead = j
                break
        if lead == -1:
            continue
        inv = pow(row[lead], q - 2, q)
        row = [(x * inv) % q for x in row]
        for prev in rref_rows:
            f = prev[lead]
            if f != 0:
                for j in range(lead, ncols):
                    prev[j] = (prev[j] - f * row[j]) % q
        rref_rows.append(row)
        pivot_cols.append(lead)
    piv_set = set(pivot_cols)
    free_cols = [j for j in range(ncols) if j not in piv_set]
    ker_basis = []
    for fc in free_cols:
        vec = [0] * ncols
        vec[fc] = 1
        for pcol, prow in zip(pivot_cols, rref_rows):
            vec[pcol] = (-prow[fc]) % q
        ker_basis.append(vec)
    return ker_basis


def left_kernel_mod_q(B: list[list[int]], q: int) -> list[list[int]]:
    M = len(B)
    BT = [[B[i][j] % q for i in range(M)] for j in range(M)]
    return right_kernel_mod_q(BT, M, q)


class MultiDimBSGS:
    def __init__(self, q: int, id_elem, mul_fn, inv_fn, pow_fn):
        self.q = q
        self.id = id_elem
        self.mul = mul_fn
        self.inv = inv_fn
        self.pow = pow_fn
        self.basis: list = []
        self.basis_idx: list[int] = []
        self.baby: dict = {}
        self.m: int = isqrt(q - 1) + 1
        self.group_ops = 0

    def _rebuild_baby(self):
        s = len(self.basis)
        q = self.q
        k = s // 2
        self.baby = {}
        if s == 0:
            self.baby[self.id] = ()
            return
        cur = [(self.id, ())]
        for j in range(k):
            bj = self.basis[j]
            nxt = []
            for elem, tup in cur:
                g = elem
                for a in range(q):
                    nxt.append((g, tup + (a,)))
                    if a + 1 < q:
                        g = self.mul(g, bj)
                        self.group_ops += 1
            cur = nxt
        if s % 2 == 0:
            for elem, tup in cur:
                self.baby[elem] = tup
        else:
            bk = self.basis[k]
            m = self.m
            for elem, tup in cur:
                g = elem
                for r0 in range(m):
                    if g not in self.baby:
                        self.baby[g] = tup + (r0,)
                    if r0 + 1 < m:
                        g = self.mul(g, bk)
                        self.group_ops += 1

    def find_coords(self, c) -> list[int] | None:
        if c == self.id:
            return [0] * len(self.basis)
        s = len(self.basis)
        if s == 0:
            return None
        q = self.q
        k = s // 2
        if s % 2 == 0:
            cur = [(self.id, ())]
            for j in range(k, s):
                bj = self.basis[j]
                nxt = []
                for elem, tup in cur:
                    g = elem
                    for a in range(q):
                        nxt.append((g, tup + (a,)))
                        if a + 1 < q:
                            g = self.mul(g, bj)
                            self.group_ops += 1
                cur = nxt
            for g_giant, tail in cur:
                target = self.mul(c, self.inv(g_giant))
                self.group_ops += 1
                if target in self.baby:
                    return list(self.baby[target]) + list(tail)
            return None
        else:
            bk_m = self.pow(self.basis[k], self.m)
            r1_max = (q - 1) // self.m + 1
            cur = []
            g = self.id
            for r1 in range(r1_max):
                cur.append((g, (r1,)))
                if r1 + 1 < r1_max:
                    g = self.mul(g, bk_m)
                    self.group_ops += 1
            for j in range(k + 1, s):
                bj = self.basis[j]
                nxt = []
                for elem, tup in cur:
                    g2 = elem
                    for a in range(q):
                        nxt.append((g2, tup + (a,)))
                        if a + 1 < q:
                            g2 = self.mul(g2, bj)
                            self.group_ops += 1
                cur = nxt
            for g_giant, tup in cur:
                target = self.mul(c, self.inv(g_giant))
                self.group_ops += 1
                if target in self.baby:
                    head = self.baby[target]
                    r0 = head[-1]
                    r1 = tup[0]
                    ak = (r0 + self.m * r1) % q
                    return list(head[:-1]) + [ak] + list(tup[1:])
            return None

    def add_basis(self, elem, idx: int):
        self.basis.append(elem)
        self.basis_idx.append(idx)
        self._rebuild_baby()


def saturate_at_q(
    B: list[list[int]], q: int, eval_fn, id_elem, mul_fn, inv_fn, pow_fn, max_rounds: int = 50
) -> tuple[list[list[int]], int, int, int]:
    M = len(B)
    cur_B = [list(row) for row in B]
    cur_det = math.prod(cur_B[j][j] for j in range(M))
    rounds = 0
    total_ops = 0
    for _ in range(max_rounds):
        if cur_det % q != 0:
            break
        ws = left_kernel_mod_q(cur_B, q)
        if not ws:
            break
        vs = []
        cs = []
        for w in ws:
            v = [sum(w[i] * cur_B[i][j] for i in range(M)) // q for j in range(M)]
            c = eval_fn(v)
            assert pow_fn(c, q) == id_elem, f"Lifted element not in G[{q}]!"
            vs.append(v)
            cs.append(c)
        bsgs = MultiDimBSGS(q, id_elem, mul_fn, inv_fn, pow_fn)
        new_rows = []
        for i, c in enumerate(cs):
            coords = bsgs.find_coords(c)
            if coords is not None:
                new_v = list(vs[i])
                for a, b_idx in zip(coords, bsgs.basis_idx):
                    if a != 0:
                        vb = vs[b_idx]
                        for j in range(M):
                            new_v[j] -= a * vb[j]
                assert eval_fn(new_v) == id_elem
                new_rows.append(new_v)
            else:
                bsgs.add_basis(c, i)
        total_ops += bsgs.group_ops
        if not new_rows:
            break
        rounds += 1
        rk, cur_B, new_det = hnf_basis(cur_B + new_rows, M)
        assert rk == M and cur_det % new_det == 0 and new_det < cur_det
        cur_det = new_det
    return cur_B, cur_det, rounds, total_ops


# ---------------------------------------------------------------------------
# AUDIT 1: Even Fundamental Discriminants -D = -4m & Lemma 2.1 / Line 455
# ---------------------------------------------------------------------------

def audit_1_even_discriminants_and_lemma21():
    print("=" * 78)
    print("AUDIT 1: Even Fundamental Discriminants -D = -4m, Lemma 2.1, & Line 455")
    print("=" * 78)

    # 1A. Density check of D^-_odd(X), D^-_even(X), D^-(X) at X = 50,000
    X = 50000
    n_odd = sum(1 for D in range(X, 2 * X + 1) if D % 4 == 3 and is_squarefree(D))
    n_even = sum(1 for m in range((X + 3) // 4, (2 * X) // 4 + 1) if m % 4 in (1, 2) and is_squarefree(m))
    pred_odd = (2.0 / math.pi**2) * X
    pred_even = (1.0 / math.pi**2) * X
    assert abs(n_odd / pred_odd - 1.0) < 0.01
    assert abs(n_even / pred_even - 1.0) < 0.01
    print(f"  1A. Dyadic counts X={X}: odd={n_odd} (pred {pred_odd:.1f}), "
          f"even={n_even} (pred {pred_even:.1f}), ratio={n_odd/n_even:.3f} (pred 2.000) [OK]")

    # 1B. Exact root counts rho_y(r^j) - rho_y(r^{j-1}) across ALL 4 cases of Lemma 2.1
    test_Ds = [
        ("odd D=7 mod 8", 3 * 7 * 19),               # 399 (7 mod 8!)
        ("odd D=3 mod 8", 3 * 5 * 13),               # 195 (3 mod 8!)
        ("even -4m, m=1 mod 4", 4 * (5 * 13)),       # 260 (m=65 = 1 mod 4)
        ("even -4m, m=2 mod 4", 4 * (2 * 3 * 5)),    # 120 (m=30 = 2 mod 4)
    ]
    for label, D in test_Ds:
        assert is_fund_neg_disc(D), f"{D} not fund disc"
        is_odd = (D % 4 == 3)
        c0 = (1 + D) // 4 if is_odd else D // 4
        for r in (2, 3, 5, 7, 11, 13):
            rhos = [1]  # j=0: rho_y(1) = 1
            for j in range(1, 5):
                mod = r ** j
                cnt = sum(
                    1 for x in range(mod)
                    if ((x * x + x + c0) if is_odd else (x * x + c0)) % mod == 0
                )
                rhos.append(cnt)
            diffs = [rhos[j] - rhos[j - 1] for j in range(1, 5)]
            if D % r != 0:
                exp = [kronecker(-D, r), 0, 0, 0]
            else:
                exp = [0, -1, 0, 0]
            assert diffs == exp, f"Lemma 2.1 mismatch for D={D}, r={r}: got {diffs}, exp {exp}"
    print("  1B. Lemma 2.1 root differences rho_y(r^j)-rho_y(r^{j-1}) verified 100% across all 4 parity/ramification cases [OK]")

    # 1C. Exact Dirichlet series identity for V(t, B; d, 0) (line 376-378)
    s_test = 1.8
    B_dir = 17
    primes_dir = sieve_primes(B_dir)
    # Sum over all B-smooth z <= 10^5 (converges accurately at s = 1.8)
    smooths = [1]
    for p in primes_dir:
        nxt = []
        for z in smooths:
            cur = z
            while cur <= 100000:
                nxt.append(cur)
                cur *= p
        smooths = nxt
    zeta_B = math.prod(1.0 / (1.0 - p ** (-s_test)) for p in primes_dir)
    for d0, k in [(3, 1), (1, 2), (1, 3), (5, 2), (2 * 7, 3)]:
        d = d0 * k * k
        # Exact mu(d/(d,z)) / phi(d/(d,z))
        lhs = 0.0
        for z in smooths:
            q_rem = d // gcd(d, z)
            # Check squarefree
            if any(q_rem % (p * p) == 0 for p in primes_dir if p <= q_rem):
                continue
            pfs = prime_factors(q_rem)
            mu_val = -1 if (len(pfs) % 2 == 1) else 1
            phi_val = math.prod(p - 1 for p in pfs)
            lhs += (mu_val / phi_val) * (z ** (-s_test))
        rhs = zeta_B
        for r in prime_factors(d0):
            rhs *= (r ** (1.0 - s_test) - 1.0) / (r - 1.0)
        for r in prime_factors(k):
            rhs *= (r ** (-s_test)) * (r ** (1.0 - s_test) - 1.0) / (r - 1.0)
        assert abs(lhs - rhs) < 1e-3, f"Dirichlet identity mismatch for d0={d0}, k={k}: {lhs} vs {rhs}"
    print("  1C. Lemma 2.1 Dirichlet series identity E_{d0 k^2}(s) verified numerically [OK]")

    # 1D. Line 455 algebraic check: exact formula for M^{>=2}_p / D_p has +p^{-3*alpha}!
    for alpha in (0.7, 0.85, 0.95):
        for p in (2, 3, 101):
            x = p ** (-alpha)
            num_exact = 4.0 * x**2 + sum((2 * e - 1) * (x ** e) for e in range(3, 60))
            den_exact = sum((2 * e - 1) * (x ** e) for e in range(1, 60))
            ratio_true = num_exact / den_exact
            ratio_fixed = (4 * x - 3 * x**2 + x**3) / (1 + x)
            ratio_paper = (4 * x - 3 * x**2) / (1 + x)
            assert abs(ratio_true - ratio_fixed) < 1e-12
            assert abs(ratio_true - ratio_paper) > 1e-12  # Strictly missing +x^3!
            if p >= 100 and alpha >= 0.9:
                assert ratio_true < 0.07  # Paper's numerical bound <= 0.07 still holds!
    print("  1D. Line 455 check: exact ratio is (4x - 3x^2 + x^3)/(1+x) [confirmed missing +x^3, <= 0.07 still holds] [OK]")

    # 1E. Live harvesting, relation verification (WITH ramified doubling!), and CRT involution on EVEN -D = -4m
    primes_200 = sieve_primes(200)
    even_Ds = []
    for m in range(1001, 1300):
        if m % 4 in (1, 2) and is_squarefree(m):
            even_Ds.append(4 * m)
        if len(even_Ds) >= 30:
            break
    B_even = 59
    checked_even_rels = 0
    doubled_rels_verified = 0
    for D in even_Ds:
        Delta = -D
        fb = [p for p in primes_200 if p <= B_even and kronecker(Delta, p) == 1]
        assert 2 not in fb  # p=2 is ramified in every even fundamental discriminant!
        pforms = []
        bp_map = {}
        for p in fb:
            pf, bp = prime_form_general(p, D)
            pforms.append(pf)
            bp_map[p] = bp
        rows_d, rows_sp, sigmas, xs = harvest_cl_relations_general(D, fb, bp_map, B_even, 400, include_ramified=True)
        idf = id_form_of(Delta)
        for row, r_sp, sig, x in zip(rows_d[:20], rows_sp[:20], sigmas[:20], xs[:20]):
            assert eval_form_vector(pforms, row, Delta) == idf, f"Even -D={D} relation failed!"
            checked_even_rels += 1
            if sig == 2:
                doubled_rels_verified += 1
                # Also verify undoubled row evaluates to a 2-torsion element (order 1 or 2) in Cl(-D)!
                f_sp = eval_form_vector(pforms, r_sp, Delta)
                assert compose_forms(f_sp, f_sp, Delta) == idf
            # Verify CRT involution x -> -x fixes y_x and negates row!
            m_val = D // 4
            assert ((-x) * (-x) + m_val) == (x * x + m_val)
            for idx, p in enumerate(fb):
                if row[idx] != 0:
                    tau_x = 1 if (x % p) == bp_map[p] else -1
                    tau_nx = 1 if ((-x) % p) == bp_map[p] else -1
                    assert tau_nx == -tau_x
    assert checked_even_rels > 200 and doubled_rels_verified > 50
    print(f"  1E. Even -D = -4m live audit (30 disc., m=1,2 mod 4): {checked_even_rels} relations verified 100% "
          f"(incl. {doubled_rels_verified} ramified sigma_D=2 doubled rows + CRT x->-x) [OK]")

    # 1F. Truncated Euler product RMS decay on EVEN discriminants -D = -4m
    primes_5k = sieve_primes(5000)
    even_euler_Ds = [4 * m for m in range(5001, 5350) if m % 4 in (1, 2) and is_squarefree(m)][:60]
    exact_hs_even = [len(all_reduced_forms(D)) for D in even_euler_Ds]
    prev_rms = 1.0
    for Y in (50, 200, 1000, 5000):
        plist = [p for p in primes_5k if p <= Y]
        errs = []
        for D, h_ex in zip(even_euler_Ds, exact_hs_even):
            prod = 1.0
            for p in plist:
                prod /= (1.0 - kronecker(-D, p) / p)
            h_est = (math.sqrt(D) / math.pi) * prod
            errs.append(h_est / h_ex - 1.0)
        rms = math.sqrt(sum(e * e for e in errs) / len(errs))
        assert rms < prev_rms
        prev_rms = rms
    print(f"  1F. Truncated Euler product on 60 even -D = -4m (D ~ 20000): RMS decayed to {prev_rms:.5f} at Y=5000 [OK]")


# ---------------------------------------------------------------------------
# AUDIT 2: Higher-Rank & Higher-Exponent q-Sylow Saturation (Odd & Even -D)
# ---------------------------------------------------------------------------

def audit_2_higher_rank_and_exponent_sylow():
    print("\n" + "=" * 78)
    print("AUDIT 2: Higher-Rank & Higher-Exponent q-Sylow Saturation & Exact SNF")
    print("=" * 78)
    primes_200 = sieve_primes(200)

    # Search for REAL fundamental discriminants (odd AND even!) with:
    #   (a) Cl[2^inf] non-cyclic AND exponent >= 4 (e.g. Z/4 x Z/2 or Z/8 x Z/2)
    #   (b) Cl[2^inf] rank >= 3 (e.g. (Z/2)^3 or Z/4 x Z/2 x Z/2)
    #   (c) Cl[3^inf] = (Z/3)^2 (non-cyclic 3-rank 2! e.g. D=4027 or D=3299)
    #   (d) Cl[3^inf] = Z/9 or Z/27 (higher 3-exponent!)
    #   (e) Cl[5^inf] = Z/25 (higher 5-exponent!)
    #   (f) Even -D = -4m with nontrivial {2,3,5}-Sylow and 2-rank >= 2!
    targets = {}
    # Known classic 3-rank-2 discriminants: 4027 (Cl = Z/3 x Z/3), 3896 = 4*974 (even! check!)
    candidates = (
        [4027, 3299, 3896, 3471]
        + [d for d in range(1000, 6000) if is_fund_neg_disc(d)]
        + [4 * m for m in range(1500, 4500) if m % 4 in (1, 2) and is_squarefree(m)]
    )
    for D in candidates:
        if len(targets) == 6:
            break
        forms = all_reduced_forms(D)
        s2 = exact_sylow_structure(forms, -D, 2)
        s3 = exact_sylow_structure(forms, -D, 3)
        s5 = exact_sylow_structure(forms, -D, 5)
        if "2_rank2_exp4" not in targets and len(s2) >= 2 and max(s2) >= 4:
            targets["2_rank2_exp4"] = (D, forms, s2, s3, s5)
        if "2_rank3" not in targets and len(s2) >= 3:
            targets["2_rank3"] = (D, forms, s2, s3, s5)
        if "3_rank2" not in targets and len(s3) >= 2:
            targets["3_rank2"] = (D, forms, s2, s3, s5)
        if "3_exp9" not in targets and s3 and max(s3) >= 9:
            targets["3_exp9"] = (D, forms, s2, s3, s5)
        if "5_exp25" not in targets and s5 and max(s5) >= 25:
            targets["5_exp25"] = (D, forms, s2, s3, s5)
        if "even_30" not in targets and D % 4 == 0 and len(s2) >= 2 and s3 and s5:
            targets["even_30"] = (D, forms, s2, s3, s5)

    assert len(targets) == 6, f"Missing target classes: {set(targets.keys())}"

    for tag, (D, forms, s2, s3, s5) in targets.items():
        Delta = -D
        h_ex = len(forms)
        B_fb = 67
        fb = [p for p in primes_200 if p <= B_fb and kronecker(Delta, p) == 1]
        M = len(fb)
        pforms = []
        bp_map = {}
        for p in fb:
            pf, bp = prime_form_general(p, D)
            pforms.append(pf)
            bp_map[p] = bp
        rows_d, _, _, _ = harvest_cl_relations_general(D, fb, bp_map, B_fb, 1500, include_ramified=True)
        rk, B_base, det_base = hnf_basis(rows_d, M)
        assert rk == M and det_base % h_ex == 0

        idf = id_form_of(Delta)
        eval_fn = lambda v, pf=pforms, dl=Delta: eval_form_vector(pf, v, dl)
        mul_fn = lambda a, b, dl=Delta: compose_forms(a, b, dl)
        pow_fn = lambda a, e, dl=Delta: pow_form(a, e, dl)

        # First saturate base lattice at 2, 3, 5 to verify raw harvesting -> exact {2,3,5}-Sylow
        B_clean = B_base
        det_clean = det_base
        for q in (2, 3, 5):
            B_clean, det_clean, _, _ = saturate_at_q(B_clean, q, eval_fn, idf, mul_fn, inv_form, pow_fn)
        assert snf_q_sylow_invariants(B_clean, 2) == s2
        assert snf_q_sylow_invariants(B_clean, 3) == s3
        assert snf_q_sylow_invariants(B_clean, 5) == s5

        # Now build a NON-SPLIT, HIGHER-EXPONENT adversarial sublattice:
        # Scale row 0 by 2^3 * 3^2 * 5^2 = 1800, AND row 1 by 2^2 * 3^3 * 5 = 540,
        # AND add row 0 + row 1 mixing so K[q^inf] has higher rank AND higher exponent!
        B_adv = [list(r) for r in B_clean]
        B_adv[0] = [1800 * x for x in B_adv[0]]
        B_adv[1] = [540 * x for x in B_adv[1]]
        # Mix in a non-diagonal unimodular-like shear before HNF
        B_adv.append([B_adv[0][j] + B_adv[1][j] for j in range(M)])
        rk_a, B_adv, det_adv = hnf_basis(B_adv, M)
        assert rk_a == M and det_adv == 1800 * 540 * det_clean

        # Run {2, 3, 5}-saturation and check EXACT termination rounds & EXACT Sylow isomorphisms!
        cur_B, cur_det = B_adv, det_adv
        rds_map = {}
        for q, max_exp in ((2, 3), (3, 3), (5, 2)):
            cur_B, cur_det, rds, _ = saturate_at_q(cur_B, q, eval_fn, idf, mul_fn, inv_form, pow_fn)
            # Round count MUST be <= max_exp (the exponent of K[q^inf]!) and strictly <= log_q(I)!
            assert 1 <= rds <= max_exp, f"Unexpected rounds {rds} > {max_exp} at q={q} on {tag}"
            rds_map[q] = rds

        assert cur_det == det_clean
        assert snf_q_sylow_invariants(cur_B, 2) == s2
        assert snf_q_sylow_invariants(cur_B, 3) == s3
        assert snf_q_sylow_invariants(cur_B, 5) == s5
        parity_str = "even" if D % 4 == 0 else "odd "
        print(f"  {tag:13s} ({parity_str} D={D:4d}, h={h_ex:3d}): "
              f"Sylow2={s2}, Sylow3={s3}, Sylow5={s5} -> exact SNF match! rounds={rds_map}")

    # Re-verify Table 2 Panel A line 964 (mixed 2^3*3^2*5*7 row-scale on D=3471)
    D3471 = 3471
    fb3 = [p for p in primes_200 if p <= 47 and kronecker(-D3471, p) == 1]
    M3 = len(fb3)
    pf3 = [prime_form_general(p, D3471)[0] for p in fb3]
    bp3 = {p: prime_form_general(p, D3471)[1] for p in fb3}
    rows3, _, _, _ = harvest_cl_relations_general(D3471, fb3, bp3, 47, 1500, include_ramified=False)
    _, B3, _ = hnf_basis(rows3, M3)
    idf3 = id_form_of(-D3471)
    ev3 = lambda v: eval_form_vector(pf3, v, -D3471)
    m3 = lambda a, b: compose_forms(a, b, -D3471)
    p3 = lambda a, e: pow_form(a, e, -D3471)
    for q in (2, 3, 5, 7):
        B3, det3, _, _ = saturate_at_q(B3, q, ev3, idf3, m3, inv_form, p3)
    assert det3 == 60
    B_mix = [list(r) for r in B3]
    B_mix[0] = [2520 * x for x in B_mix[0]]
    _, B_mix, det_mix = hnf_basis(B_mix, M3)
    rk_f2_mix = rank_mod_q(B_mix, M3, 2)
    tot_r, tot_o = 0, 0
    cur_B, cur_det = B_mix, det_mix
    for q in (2, 3, 5):
        cur_B, cur_det, rds, ops = saturate_at_q(cur_B, q, ev3, idf3, m3, inv_form, p3)
        tot_r += rds
        tot_o += ops
    assert cur_det // 60 == 7 and rk_f2_mix == 7 and tot_r == 6 and tot_o == 29
    print(f"  Table 2 Panel A mixed-scale re-check (D=3471): rk_F2={rk_f2_mix}, rounds={tot_r}, "
          f"BSGS ops={tot_o}, post-sat I={cur_det//60} [EXACT MATCH to Table 2!]")


# ---------------------------------------------------------------------------
# AUDIT 3: Theorem 1.2 Exponent Bug & Proposition 3.3 Genus Character Identity
# ---------------------------------------------------------------------------

def audit_3_euler_bug_and_genus_identity():
    print("\n" + "=" * 78)
    print("AUDIT 3: Theorem 1.2 Range 2/3 Exponent Check & Prop. 3.3 Genus Identity")
    print("=" * 78)

    # 3A. Verify exact failure of Paper #2 line 738 at Y = X^{1/4} vs our repaired parameters
    # Paper #2 claims: X^{-2/100} + X^{-2c''} << 1 / (Y ln Y) for all Y <= X^{1/4}.
    # At Y = X^{1/4}, 1/(Y ln Y) = 4 * X^{-0.25} / ln X, which is SMALLER than X^{-0.02}!
    for log10X in (30, 50, 100):
        lnX = log10X * math.log(10.0)
        Y_max = math.exp(0.25 * lnX)
        target_var = 1.0 / (Y_max * math.log(Y_max))
        paper_range2_sq = math.exp(-0.02 * lnX)
        assert paper_range2_sq > 1e3 * target_var, "Range 2 squared error exceeds 1/(Y ln Y) at Y=X^{1/4}!"
        # Check repaired choice: W = X^{3/4}, Heath-Brown sigma = 4/5, T = X^{1/5}, Z = exp((ln X)^3)
        # Range 1 off-diag: W / (X ln X) = X^{-1/4} / ln X <= 1/(Y ln Y)
        # Range 2: (X^{3/4})^{-1/5} = X^{-0.15} => squared = X^{-0.30} << X^{-0.25}/ln X
        # Heath-Brown zero count: X^{3(1/5)/(6/5)} * (X^{1/5})^{(7/5)/(6/5)} = X^{1/2 + 7/30} = X^{11/15}
        hb_exp = 3.0 * 0.2 / 1.2 + 0.2 * (3.0 - 1.6) / 1.2
        assert abs(hb_exp - 11.0 / 15.0) < 1e-12
        rep_range2_sq = math.exp(-0.30 * lnX)
        assert rep_range2_sq < target_var
    print("  3A. Confirmed line 738 bug: X^{-0.02} >> X^{-0.25}/ln X at Y=X^{1/4}; "
          "repaired W=X^{3/4}, Z=exp((ln X)^3), HB(sigma=4/5, T=X^{1/5}) gives exc. O(X^{-0.26}) [OK]")

    # 3B. Verify Proposition 3.3 Case 2 exact genus-character identity on BOTH odd & even -D:
    #   sum_{p in F_split} w(p) (1 - psi([p])) == 1/2 sum_{p nmid D} w(p) (1 + chi_{-D}(p) - chi_{d1}(p) - chi_{d2}(p))
    #   AND verify that EVERY real genus character of even -D = -4m factors into coprime fund. disc. d1*d2 = -D!
    primes_500 = sieve_primes(500)
    genus_cases = [
        (-15, -3, 5),           # odd composite -15 = (-3)(+5)
        (-35, -7, 5),           # odd composite -35 = (-7)(+5)
        (-20, -4, 5),           # even m=1 mod 4: -20 = (-4)(+5)
        (-24, -3, 8),           # even m=2 mod 4: -24 = (-3)(+8)
        (-40, -8, 5),           # even m=2 mod 4: -40 = (-8)(+5)
        (-120, -15, 8),         # even 3-factor: -120 = (-15)(+8)
        (-120, -24, 5),         # even 3-factor: -120 = (-24)(+5)
        (-120, -3, 40),         # even 3-factor: -120 = (-3)(+40)
    ]
    for Delta, d1, d2 in genus_cases:
        D = -Delta
        assert d1 * d2 == Delta and gcd(abs(d1), abs(d2)) == 1
        lhs = 0.0
        rhs = 0.0
        for p in primes_500:
            if D % p == 0:
                continue
            w = math.log(p) / (p ** 0.5)  # arbitrary test weight phi(p/B) ln p
            cD = kronecker(Delta, p)
            c1 = kronecker(d1, p)
            c2 = kronecker(d2, p)
            assert c1 * c2 == cD
            if cD == 1:
                assert c1 == c2
                lhs += w * (1 - c1)
            rhs += 0.5 * w * (1 + cD - c1 - c2)
        assert abs(lhs - rhs) < 1e-12
    print("  3B. Proposition 3.3 Case 2 genus identity verified to 1e-12 on odd & even (m=1,2 mod 4) discriminants [OK]")


# ---------------------------------------------------------------------------
# AUDIT 4: Theorem 1.3 (No-Low-Weight-Kernel) — R_pruned vs R_pruned^split
# ---------------------------------------------------------------------------

def audit_4_no_low_weight_odd_and_even():
    print("\n" + "=" * 78)
    print("AUDIT 4: Theorem 1.3 (No-Low-Weight-Kernel) — Odd & Even -D, Doubled vs Split")
    print("=" * 78)
    primes_100 = sieve_primes(100)

    # Test BOTH a composite odd discriminant AND an even discriminant -D = -4m
    for label, D in [("composite odd D=10003 (7*1429)", 10003), ("even D=10004 (4*41*61)", 10004),
                     ("even D=10024 (4*2*7*179)", 4 * 2506)]:
        assert is_fund_neg_disc(D), f"{D} not fund disc"
        Delta = -D
        B_fb = 67
        fb = [p for p in primes_100 if p <= B_fb and kronecker(Delta, p) == 1]
        M = len(fb)
        bp_map = {p: prime_form_general(p, D)[1] for p in fb}
        rows_d, rows_sp, sigmas, _ = harvest_cl_relations_general(D, fb, bp_map, B_fb, 2500, include_ramified=True)
        N_sm = len(rows_sp)
        frac_doubled = sum(1 for s in sigmas if s == 2) / N_sm

        # 1. For EVERY odd prime q in {3, 5, 7, 11}, ker_{F_q}(R_pruned) == ker_{F_q}(R_pruned^split) IDENTICALLY!
        for q in (3, 5, 7, 11):
            k_d = right_kernel_mod_q(rows_d, M, q)
            k_sp = right_kernel_mod_q(rows_sp, M, q)
            assert k_d == k_sp, f"Odd q={q} kernel mismatch between R_pruned and R_pruned^split!"

        # 2. On even D = 4m, confirm a large fraction (~0.5) of rows have sigma_D = 2 (vanishing mod 2 in R_pruned!)
        if D % 4 == 0:
            assert frac_doubled > 0.35, f"Expected significant ramified doubling on even D={D}, got {frac_doubled}"

        # 3. Verify exact deterministic co-occurrence inequality AND W(supp(v)) >= 1/65 on R_pruned^split
        d1 = [0.0] * M
        C_mat = [[0.0] * M for _ in range(M)]
        for row in rows_sp:
            for i in range(M):
                ai = abs(row[i])
                if ai == 1:
                    d1[i] += 1.0 / N_sm
                    for j in range(M):
                        if i != j and row[j] != 0:
                            C_mat[i][j] += 1.0 / N_sm
        ker_cnt = 0
        for q in (2, 3, 5, 7, 11):
            for v in right_kernel_mod_q(rows_sp, M, q):
                S = [i for i, x in enumerate(v) if x != 0]
                lhs = sum(d1[i] for i in S)
                rhs = sum(C_mat[i][j] for i in S for j in S if i != j)
                W_S = sum(2.0 / fb[i] for i in S)
                assert lhs <= rhs + 1e-12
                assert W_S >= 1.0 / 65.0
                ker_cnt += 1
        print(f"  {label:38s}: M={M:2d}, N={N_sm:3d}, ram-doubled={100*frac_doubled:4.1f}%, "
              f"ker_odd_eq=EXACT, {ker_cnt} ker vecs >= 1/65 [OK]")


# ---------------------------------------------------------------------------
# AUDIT 5: Theorem 1.4 (F_p* Explicit RSW93 Small-Bias Set & v_q(p-1) >= 3)
# ---------------------------------------------------------------------------

def rsw93_small_bias_set(N: int, Q_lo: int, Q_hi: int) -> list[int]:
    """
    Explicit deterministic small-bias multiset on arbitrary Z/NZ WITHOUT factoring N:
      S = { floor(a * N / q) mod N : q prime in [Q_lo, Q_hi], q nmid N, 0 <= a < q }
    For every nonzero k in {1, ..., N-1}, the phase sum over 0 <= a < q is a pure
    geometric series with bias <= 1/(2 min(c-1, q-c)) where c = k*N^{-1} mod q,
    failing for at most (2m+1) ln N primes q!
    """
    primes = [q for q in sieve_primes(Q_hi) if q >= Q_lo and N % q != 0]
    S = []
    for q in primes:
        for a in range(q):
            S.append((a * N) // q)
    return S


def primitive_root(p: int) -> int:
    phi = p - 1
    facs = prime_factors(phi)
    for g in range(2, p):
        if all(pow(g, phi // q, p) != 1 for q in facs):
            return g
    raise RuntimeError("No primitive root")


def audit_5_dlp_rsw_and_high_prime_power():
    print("\n" + "=" * 78)
    print("AUDIT 5: Theorem 1.4 — Explicit RSW93 Small-Bias on Z/(p-1)Z & v_q(p-1) >= 3")
    print("=" * 78)

    # 5A. Explicit deterministic small-bias set on Z/(p-1)Z for BOTH safe prime & composite p-1!
    for label, p in [("safe prime p=2039 (2*1019)", 2039), ("composite p=2521 (2^3*3^2*5*7)", 2521)]:
        phi = p - 1
        g = primitive_root(p)
        # Construct RSW93 explicit deterministic small-bias set (NO factorization of phi!)
        S_rsw = rsw93_small_bias_set(phi, 40, 120)
        # Exact Fourier bias via FFT over Z/phi Z
        ind_S = np.zeros(phi, dtype=np.float64)
        for s in S_rsw:
            ind_S[s] += 1.0 / len(S_rsw)
        fft_S = np.abs(np.fft.fft(ind_S))
        delta = float(np.max(fft_S[1:]))
        assert delta < 0.25, f"Expected small bias on {label}, got delta={delta}"

        # Verify exact multiplicative Parseval bound on B-smooth hit rates in F_p*
        B = 29
        fb = sieve_primes(B)
        smooth = [1 if factor_over_base(n, fb) is not None else 0 for n in range(p)]
        smooth[0] = 0
        rho_B = sum(smooth) / phi
        pow_g = [1] * phi
        for t in range(1, phi):
            pow_g[t] = (pow_g[t - 1] * g) % p
        ind_sm_log = np.array([smooth[pow_g[t]] for t in range(phi)], dtype=np.float64)
        hit_rates = np.real(np.fft.ifft(np.fft.fft(ind_sm_log) * np.conj(np.fft.fft(ind_S))))
        emp_mean = float(np.mean(hit_rates))
        emp_var = float(np.var(hit_rates))
        parseval_ub = (delta ** 2) * rho_B * (1.0 - rho_B)
        hits_ok = int(np.sum(hit_rates > 1e-12))
        assert abs(emp_mean - rho_B) < 1e-9
        assert emp_var <= parseval_ub + 1e-12
        assert hits_ok == phi
        print(f"  5A. RSW93 on {label}: |S|={len(S_rsw)}, exact FFT bias delta={delta:.4f} (< 0.25!), "
              f"Var={emp_var:.2e} <= {parseval_ub:.2e}, hits={hits_ok}/{phi} [OK]")

    # 5B. Cyclic q-saturation when v_q(p-1) >= 3 AND non-split q^3 | I' + large prime Q!
    # Use p = 2161 (p-1 = 2^4 * 3^3 * 5) and p = 5009 (p-1 = 2^4 * 313, large Q = 313!)
    for p, small_qs, large_Q in [(2161, (2, 3, 5), None), (5009, (2,), 313)]:
        phi = p - 1
        fb = sieve_primes(23)  # M = 9 primes
        M = len(fb)
        rows = []
        for a in range(1, 8 * p):
            ea = factor_over_base(a, fb)
            if ea is None:
                continue
            eb = factor_over_base(a + p, fb)
            if eb is None:
                continue
            rows.append([ea[i] - eb[i] for i in range(M)])
        # Adjoin (p-1) I_M
        fermat = [[phi if i == j else 0 for j in range(M)] for i in range(M)]
        rk, B_full, det_full = hnf_basis(rows + fermat, M)
        assert rk == M and det_full % phi == 0

        def eval_fp(v, pp=p, fbp=fb):
            acc = 1
            for l, e in zip(fbp, v):
                e_mod = e % (pp - 1)
                acc = (acc * pow(l, e_mod, pp)) % pp
            return acc

        mul_fp = lambda x, y, pp=p: (x * y) % pp
        inv_fp = lambda x, pp=p: pow(x, pp - 2, pp)
        pow_fp = lambda x, e, pp=p: pow(x, e, pp)

        # Ensure baseline I = 1
        for q in prime_factors(phi):
            if q <= 313:
                B_full, det_full, _, _ = saturate_at_q(B_full, q, eval_fp, 1, mul_fp, inv_fp, pow_fp)
        assert det_full == phi

        # Corrupt B_full with:
        #   - spurious prime 997 (not dividing p-1)
        #   - high prime-power non-split corruption: scale row 0 by 2^4 * 3^3 * 5 * 997 and row 1 by 2^3 * 3^2
        B_bad = [list(r) for r in B_full]
        B_bad[0] = [(16 * 27 * 5 * 997) * x for x in B_bad[0]]
        B_bad[1] = [(8 * 9) * x for x in B_bad[1]]
        _, B_bad, _ = hnf_basis(B_bad, M)

        # Step 1: Adjoin (p-1) I_M -> MUST strip spurious prime 997 AND cap exponent of K' at p-1!
        _, B_ferm, det_ferm = hnf_basis(B_bad + fermat, M)
        I_ferm = det_ferm // phi
        assert I_ferm % 997 != 0
        for r_bad in prime_factors(I_ferm):
            assert phi % r_bad == 0, f"Spurious prime {r_bad} survived +(p-1)I_M!"

        # Step 2: Saturate at small_qs (where v_q(p-1) >= 3!)
        cur_B, cur_det = B_ferm, det_ferm
        rds_info = {}
        for q in small_qs:
            cur_B, cur_det, rds, _ = saturate_at_q(cur_B, q, eval_fp, 1, mul_fp, inv_fp, pow_fp)
            assert rds <= v_p(phi, q), f"Exceeded v_{q}(p-1)={v_p(phi, q)} rounds!"
            rds_info[q] = rds
            assert (cur_det // phi) % q != 0
        assert cur_det == phi
        print(f"  5B. High prime-power F_{p}^* (p-1={phi}): I_ferm={I_ferm} (997 killed) -> "
              f"sat I={cur_det//phi}, rounds={rds_info} <= v_q(p-1) [OK]")

        # Step 3: If large_Q present, build index-Q sublattice & verify r_Q == 2 + exact DLP equivalence
        if large_Q is not None:
            idx_nz = next(i for i, row in enumerate(cur_B) if sum(row) % large_Q != 0)
            inv_s = pow(sum(cur_B[idx_nz]) % large_Q, large_Q - 2, large_Q)
            sub_Q = []
            for i, row in enumerate(cur_B):
                if i == idx_nz:
                    sub_Q.append([large_Q * x for x in row])
                else:
                    c_mul = (sum(row) * inv_s) % large_Q
                    sub_Q.append([row[j] - c_mul * cur_B[idx_nz][j] for j in range(M)])
            _, B_subQ, det_subQ = hnf_basis(sub_Q + fermat, M)
            assert det_subQ == large_Q * phi
            ws_Q = left_kernel_mod_q(B_subQ, large_Q)
            assert len(ws_Q) == 2
            c1 = eval_fp([sum(ws_Q[0][i] * B_subQ[i][j] for i in range(M)) // large_Q for j in range(M)])
            c2 = eval_fp([sum(ws_Q[1][i] * B_subQ[i][j] for i in range(M)) // large_Q for j in range(M)])
            assert pow(c1, large_Q, p) == 1 and pow(c2, large_Q, p) == 1 and c1 != 1 and c2 != 1
            alpha_q = next(a for a in range(1, large_Q) if pow(c1, a, p) == c2)
            assert pow(c1, alpha_q, p) == c2
            print(f"      Large Q={large_Q} | (p-1) index-Q sublattice: r_Q=2, c1={c1}, c2={c2}, "
                  f"exact log_c1(c2)={alpha_q} [OK]")


# ---------------------------------------------------------------------------
# AUDIT 6: Theorem 1.5 Obstructions (Even-D Adversary Bug, Norm Bound, H-M)
# ---------------------------------------------------------------------------

def audit_6_obstructions_and_bib():
    print("\n" + "=" * 78)
    print("AUDIT 6: Theorem 1.5 — Even-D Zero-Sum Bug, Norm Bound, H-M Boundary & Bib")
    print("=" * 78)
    primes_100 = sieve_primes(100)

    # 6A. Demonstrate exact q=2 density bug in R^{(F_2)}(D) on EVEN discriminants -D = -4m
    #     when filtered on doubled R_pruned(D) (eq. (246)) vs undoubled R^split!
    # Pick 8 even discriminants -4*m where m is prime (m = 1 mod 4) so ONLY r=2 ramifies!
    even_m_primes = [m for m in sieve_primes(3000) if m > 1000 and m % 4 == 1][:8]
    fracs_doubled_q2 = []
    fracs_undoubled_q2 = []
    fracs_doubled_q3 = []
    B_adv = 59
    for m in even_m_primes:
        D = 4 * m
        Delta = -D
        fb = [p for p in primes_100 if p <= B_adv and kronecker(Delta, p) == 1]
        bp_map = {p: prime_form_general(p, D)[1] for p in fb}
        rows_d, rows_sp, sigmas, _ = harvest_cl_relations_general(D, fb, bp_map, B_adv, 5000, include_ramified=True)
        # Paper #2 eq. (246) filters rows_d by sum(row) % q == 0:
        f2_doubled = [r for r in rows_d if sum(r) % 2 == 0]
        f2_undoubled = [r for r, rsp in zip(rows_d, rows_sp) if sum(rsp) % 2 == 0]
        f3_doubled = [r for r in rows_d if sum(r) % 3 == 0]
        fracs_doubled_q2.append(len(f2_doubled) / len(rows_d))
        fracs_undoubled_q2.append(len(f2_undoubled) / len(rows_d))
        fracs_doubled_q3.append(len(f3_doubled) / len(rows_d))
        # Both force 1 in ker_{F_2} on rows_d!
        assert all(sum(r) % 2 == 0 for r in f2_doubled)
        assert all(sum(r) % 2 == 0 for r in f2_undoubled)

    avg_d2 = sum(fracs_doubled_q2) / len(fracs_doubled_q2)
    avg_u2 = sum(fracs_undoubled_q2) / len(fracs_undoubled_q2)
    avg_d3 = sum(fracs_doubled_q3) / len(fracs_doubled_q3)
    # Confirm doubled q=2 density is ~0.75 (NOT 0.50!), while undoubled q=2 is ~0.50 and q=3 is ~0.33!
    assert avg_d2 > 0.65, f"Expected doubled q=2 density ~0.75 on even -4m, got {avg_d2}"
    assert 0.42 < avg_u2 < 0.58, f"Expected undoubled q=2 density ~0.50, got {avg_u2}"
    assert 0.25 < avg_d3 < 0.42, f"Expected doubled q=3 density ~0.33, got {avg_d3}"
    print(f"  6A. Confirmed Obstruction 2(c) q=2 density bug on 8 even -D=-4m (m prime):")
    print(f"      Eq. (246) doubled R_pruned filter at q=2: row frac = {avg_d2:.3f} (NOT 0.500!!)")
    print(f"      Undoubled split filter at q=2           : row frac = {avg_u2:.3f} (~0.500!)")
    print(f"      Eq. (246) doubled filter at q=3         : row frac = {avg_d3:.3f} (~0.333!) [OK]")

    # 6B. Universal norm lower bound prod p^{|r_p|} >= D/4 on EVEN discriminants -D = -4m
    even_norm_checked = 0
    min_ratio = float("inf")
    for m in even_m_primes[:5]:
        D = 4 * m
        Delta = -D
        fb = [p for p in primes_100 if p <= 59 and kronecker(Delta, p) == 1]
        bp_map = {p: prime_form_general(p, D)[1] for p in fb}
        rows_d, _, _, _ = harvest_cl_relations_general(D, fb, bp_map, 59, 600, include_ramified=False)
        for row in rows_d:
            if any(x != 0 for x in row):
                np_val = math.prod(p ** abs(e) for p, e in zip(fb, row) if e != 0)
                assert np_val >= D / 4.0
                min_ratio = min(min_ratio, np_val / (D / 4.0))
                even_norm_checked += 1
        # Mixed-sign pairwise differences
        for i in range(min(25, len(rows_d))):
            for j in range(i + 1, min(25, len(rows_d))):
                diff = [rows_d[i][k] - rows_d[j][k] for k in range(len(fb))]
                if any(x != 0 for x in diff):
                    np_val = math.prod(p ** abs(e) for p, e in zip(fb, diff) if e != 0)
                    assert np_val >= D / 4.0
                    min_ratio = min(min_ratio, np_val / (D / 4.0))
                    even_norm_checked += 1
    assert even_norm_checked > 500
    print(f"  6B. Universal norm lower bound prod p^|r_p| >= D/4 on even -D=-4m: "
          f"{even_norm_checked} primitive rels, min ratio = {min_ratio:.4f} >= 1.0 [OK]")

    # 6C. Hafner-McCurley smooth-A boundary: A < sqrt(D)/2 ALWAYS reduced vs (sqrt(D)/2, sqrt(D/3)) NOT always reduced!
    D_hm = 10007  # sqrt(D)/2 = 50.017, sqrt(D/3) = 57.755
    reduced_below_half = 0
    nonreduced_between = 0
    for A in range(2, 58):
        for b in range(-A + 1, A + 1):
            if (b * b + D_hm) % (4 * A) != 0:
                continue
            c = (b * b + D_hm) // (4 * A)
            if gcd(gcd(A, abs(b)), c) != 1:
                continue
            red = reduce_form(A, b, c)
            if A < 0.5 * math.sqrt(D_hm):
                assert red[0] == A, f"Form ({A},{b},{c}) with A < sqrt(D)/2 was NOT reduced!"
                reduced_below_half += 1
            elif A < math.sqrt(D_hm / 3.0):
                if red[0] < A:
                    nonreduced_between += 1
    assert reduced_below_half > 0 and nonreduced_between > 0
    print(f"  6C. Hafner-McCurley boundary (D={D_hm}): {reduced_below_half}/{reduced_below_half} forms with A<sqrt(D)/2 "
          f"already reduced; {nonreduced_between} non-reduced forms found in (sqrt(D)/2, sqrt(D/3)) [OK]")

    # 6D. Check unused bibitems in manuscript .tex
    tex_path = os.path.join(
        os.path.dirname(os.path.dirname(os.path.abspath(__file__))),
        "paper",
        "almost_all_deterministic_class_group_structure.tex",
    )
    with open(tex_path, "r", encoding="utf-8") as f:
        tex = f.read()
    bib_start = tex.index(r"\begin{thebibliography}")
    body = tex[:bib_start]
    bib = tex[bib_start:]
    bibkeys = re.findall(r"\\bibitem\{([^}]+)\}", bib)
    cited = set()
    for m in re.finditer(r"\\cite(?:\[[^\]]*\])?\{([^}]+)\}", body):
        for k in m.group(1).split(","):
            cited.add(k.strip())
    unused = [k for k in bibkeys if k not in cited]
    missing = [k for k in cited if k not in bibkeys]
    assert not missing, f"Undefined citations: {missing}"
    print(f"  6D. Bibliography audit: {len(bibkeys)} entries, {len(missing)} undefined, "
          f"{len(unused)} uncited ({unused}) [OK]")


if __name__ == "__main__":
    t0 = time.perf_counter()
    audit_1_even_discriminants_and_lemma21()
    audit_2_higher_rank_and_exponent_sylow()
    audit_3_euler_bug_and_genus_identity()
    audit_4_no_low_weight_odd_and_even()
    audit_5_dlp_rsw_and_high_prime_power()
    audit_6_obstructions_and_bib()
    dt = time.perf_counter() - t0
    print(f"\nALL ADVERSARIAL REFEREE AUDIT TESTS PASSED in {dt:.2f}s (exit 0).")
    sys.exit(0)
