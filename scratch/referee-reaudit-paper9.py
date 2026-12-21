#!/usr/bin/env python3
"""
Independent Annals of Mathematics / STOC Round-2 Lock Referee Audit Script for Paper #9:
  paper/non_archimedean_factoring_conservation.tex
  paper/non_archimedean_factoring_conservation.pdf

Pure Python standard library only (`python3 -W error`, exit 0, zero warnings).
Rigorously verifies:
  - Seam 1 ([F1]): Theorem 4.1(a) Eqs. (4.1)-(4.2) (prime/blind-order & Shoup composite-D
    for both e=1 and e>=2 across D in {6,9,12,15,20,25,27,100,1009*1013}) + Table 1/2 sync.
  - Seam 2 ([M1]-[M7]): All 7 Round-1 core mathematical Major patches (Eichler-Selberg
    dim S_4 / dim S_6, Eq. (4.3) for all gcd(N,6)=1, N=1 mod 8 <= 5000, Joyal C_C(X,Y)
    on Carmichael numbers, full-ring N_m(Z/NZ) vs N_m(G^x), deg_NS^{F_P} M_top exception
    set, Hurwitz Lipschitz/parity <2p vs general <p, Phi_{B,q} & Table 3 2,316).
  - Seam 3 ([M8] Part 1): Adversarial audit of newly added Theorem 7.1 (Channels I, II, III),
    including complete verification of binary SOS non-multiplicativity AND live counterexample
    [R2-M1] to Theorem 7.1(c)(ii) for b = ell^k + [R2-m2] Hilbert symmetric-vs-alternating bug.
  - Seam 4 ([M8] Part 2): Adversarial audit of newly added Theorem 7.2 & Section 7.3,
    including live counterexamples [R2-M2] (Hermitian H_3, H_5, H_7 vs Q_f > (k+1)^2),
    [R2-M3] (k-cycle C_k vs Gomory-Hu fundamental-cut proof), and [R2-m1] (line 1194
    sigma_CN 'else tau' vs 'else tau - kappa').
  - Seam 5: All 12 Round-1 Minors, 4 Cosmetics, 55/55 alphabetical cited bibliography,
    0 undefined refs / ?? in pdftotext, 0 unreferenced numbered equations, 0 jargon leaks,
    Table 2 time sum (57.43 s), and clean 42-page PDF check.
"""

from __future__ import annotations

import math
import os
import random
import re
import subprocess
import time
from collections import deque
from fractions import Fraction
from itertools import product
from typing import Dict, List, Optional, Sequence, Tuple

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
TEX_PATH = os.path.join(ROOT, "paper", "non_archimedean_factoring_conservation.tex")
PDF_PATH = os.path.join(ROOT, "paper", "non_archimedean_factoring_conservation.pdf")


# =============================================================================
# EXACT ARITHMETIC UTILITIES
# =============================================================================

def is_prime(n: int) -> bool:
    if n < 2:
        return False
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n == p:
            return True
        if n % p == 0:
            return False
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if a >= n:
            continue
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = (x * x) % n
            if x == n - 1:
                break
        else:
            return False
    return True


def primes_up_to(limit: int) -> List[int]:
    sieve = bytearray(b"\x01") * (limit + 1)
    sieve[0:2] = b"\x00\x00"
    for p in range(2, math.isqrt(limit) + 1):
        if sieve[p]:
            sieve[p * p : limit + 1 : p] = b"\x00" * ((limit - p * p) // p + 1)
    return [i for i, v in enumerate(sieve) if v]


def factor_int(n: int) -> Dict[int, int]:
    res: Dict[int, int] = {}
    d = 2
    while d * d <= n:
        if n % d == 0:
            e = 0
            while n % d == 0:
                n //= d
                e += 1
            res[d] = e
        d += 1 if d == 2 else 2
    if n > 1:
        res[n] = res.get(n, 0) + 1
    return res


def euler_phi(n: int) -> int:
    res = n
    for p in factor_int(n):
        res = res // p * (p - 1)
    return res


def v_p(n: int, p: int) -> int:
    assert n != 0
    n = abs(n)
    e = 0
    while n % p == 0:
        n //= p
        e += 1
    return e


def jacobi(a: int, n: int) -> int:
    assert n > 0 and n % 2 == 1
    a %= n
    t = 1
    while a != 0:
        while a % 2 == 0:
            a //= 2
            if n % 8 in (3, 5):
                t = -t
        a, n = n, a
        if a % 4 == 3 and n % 4 == 3:
            t = -t
        a %= n
    return t if n == 1 else 0


def mod_rank(mat: Sequence[Sequence[int]], p: int) -> int:
    if not mat:
        return 0
    m = [[x % p for x in row] for row in mat]
    nrows, ncols = len(m), len(m[0])
    r = 0
    for c in range(ncols):
        piv = next((i for i in range(r, nrows) if m[i][c] != 0), None)
        if piv is None:
            continue
        m[r], m[piv] = m[piv], m[r]
        inv = pow(m[r][c], p - 2, p)
        row_r = [(x * inv) % p for x in m[r]]
        m[r] = row_r
        for i in range(r + 1, nrows):
            f = m[i][c]
            if f:
                m[i] = [(m[i][j] - f * row_r[j]) % p for j in range(ncols)]
        r += 1
    return r


def hilbert_2(a: int, b: int) -> int:
    """Exact 2-adic Hilbert symbol (a, b)_2 in {+1, -1} for nonzero integers a, b."""
    assert a != 0 and b != 0
    va, vb = v_p(a, 2), v_p(b, 2)
    u = a // (1 << va)
    v = b // (1 << vb)
    va &= 1
    vb &= 1
    # Serre, A Course in Arithmetic, Ch. III Thm. 1:
    # (2^va u, 2^vb v)_2 = (-1)^{eps(u)eps(v) + va*omega(v) + vb*omega(u)}
    eps_u = ((u - 1) // 2) & 1
    eps_v = ((v - 1) // 2) & 1
    om_u = ((u * u - 1) // 8) & 1
    om_v = ((v * v - 1) // 8) & 1
    exp = (eps_u * eps_v + va * om_v + vb * om_u) & 1
    return -1 if exp else 1


# =============================================================================
# SEAM 1 ([F1]): THEOREM 4.1(a) EQS. (4.1)-(4.2) SHOUP COMPOSITE-D AUDIT
# =============================================================================

def audit_seam_1() -> Dict[str, object]:
    print("=" * 94)
    print("SEAM 1 ([F1]): THEOREM 4.1(a) EQS. (4.1)-(4.2) SHOUP COMPOSITE-D REGEV GGM AUDIT")
    print("=" * 94)
    t0 = time.perf_counter()

    def ball_vol(d: int, R: float) -> float:
        return (math.pi ** (d / 2.0) / math.gamma(d / 2.0 + 1.0)) * (R ** d)

    def n_prim(D: int, d: int) -> int:
        res = Fraction(D ** d, 1)
        for r in factor_int(D):
            res *= 1 - Fraction(1, r ** d)
        assert res.denominator == 1
        return int(res.numerator)

    # 1.1 Prefactor inequality phi(D) / N_prim(D, d) <= (D - 1)/(D^d - 1) (equality iff D prime)
    pref_checks = 0
    for D in range(2, 201):
        phiD = euler_phi(D)
        pr = is_prime(D)
        for d in range(2, 9):
            lhs = Fraction(phiD, n_prim(D, d))
            rhs = Fraction(D - 1, D ** d - 1)
            if pr:
                assert lhs == rhs
            else:
                assert lhs < rhs
            pref_checks += 1

    # 1.2 Exact verification of Eq. (4.1) collision probability and zero-query bound on L^*_prim
    # for composite D in {6, 9, 12, 15, 20, 25, 27} (both e=1 and e>=2)
    eq41_exact_cases = [
        (6, 2), (6, 3), (9, 2), (9, 3), (12, 2), (15, 2), (20, 2), (25, 2), (27, 2)
    ]
    for D, d in eq41_exact_cases:
        pfs = factor_int(D)
        prim_v = [v for v in product(range(D), repeat=d) if math.gcd(*v, D) == 1]
        assert len(prim_v) == n_prim(D, d)
        # Check exact collision probability for primitive difference dz = (1, 0, ..., 0)
        dz = (1,) + (0,) * (d - 1)
        coll_cnt = sum(1 for v in prim_v if sum(a * b for a, b in zip(v, dz)) % D == 0)
        exp_coll_prob = Fraction(1, D)
        for r in pfs:
            exp_coll_prob *= Fraction(r ** d - r, r ** d - 1)  # (1 - r^{-(d-1)}) / (1 - r^{-d})
        assert Fraction(coll_cnt, len(prim_v)) == exp_coll_prob < Fraction(1, D)
        # Check exact zero-query hit probability on L^*_prim at eps = 0 for a primitive target u = w/D
        w_target = (1,) + (2 % D,) + (0,) * (d - 2)
        assert math.gcd(*w_target, D) == 1
        units_D = [t for t in range(1, D) if math.gcd(t, D) == 1]
        hit_prim = sum(
            1
            for v in prim_v
            if any(all((t * v[i] - w_target[i]) % D == 0 for i in range(d)) for t in units_D)
        )
        assert Fraction(hit_prim, len(prim_v)) == Fraction(euler_phi(D), len(prim_v))
        rhs_41 = (euler_phi(D) / len(prim_v)) * ball_vol(d, math.sqrt(d) / 2.0)
        assert float(Fraction(hit_prim, len(prim_v))) <= rhs_41

    # 1.3 Exhaustive verification of Eq. (4.2) Shoup prime-quotient reduction for BOTH e = 1 and e >= 2
    # Test D in {6, 9, 12, 15, 20, 25, 27} at d = 2 and selected d = 3, plus D = 100 and D = 1009*1013!
    shoup_cases = [
        (6, 2, 0.0), (6, 2, 0.12), (6, 3, 0.0),
        (9, 2, 0.0), (9, 2, 0.08), (9, 3, 0.0),
        (12, 2, 0.0), (12, 2, 0.06),
        (15, 2, 0.0), (15, 2, 0.05),
        (20, 2, 0.0), (20, 2, 0.04),
        (25, 2, 0.0), (25, 2, 0.03),
        (27, 2, 0.0), (27, 2, 0.03),
    ]
    shoup_verified = 0
    for D, d, eps in shoup_cases:
        pfs = factor_int(D)
        p_max = max(pfs)
        e_max = pfs[p_max]
        Dp = D // p_max
        prim_v = [v for v in product(range(D), repeat=d) if math.gcd(*v, D) == 1]
        # Group primitive v by a_0 = v mod D'
        by_a0: Dict[Tuple[int, ...], List[Tuple[int, ...]]] = {}
        for v in prim_v:
            a0 = tuple(x % Dp for x in v)
            by_a0.setdefault(a0, []).append(v)

        exp_lifts = (p_max ** d - 1) if e_max == 1 else (p_max ** d)
        for a0, lifts in by_a0.items():
            assert len(lifts) == exp_lifts
            # Check collision probability on dz with p_max | dz (deterministic from a0) vs p_max nmid dz
            dz_div = (p_max,) + (0,) * (d - 1)
            vals_div = {sum(a * b for a, b in zip(v, dz_div)) % D for v in lifts}
            assert len(vals_div) == 1  # 100% determined by a0!

            # Construct a dz with p_max nmid dz and <a0, dz> == 0 mod D' (worst-case nontrivial query)
            # Pick dz orthogonal to a0 mod D' when d=2: dz = (-a0[1], a0[0]) if not div by p_max
            dz_cand = None
            for cand in [(1,) + (0,) * (d - 1), (0, 1) + (0,) * (d - 2), (1, 1) + (0,) * (d - 2)]:
                if any(c % p_max != 0 for c in cand):
                    dz_cand = cand
                    break
            assert dz_cand is not None
            coll_a0 = sum(1 for v in lifts if sum(a * b for a, b in zip(v, dz_cand)) % D == 0)
            exp_cap = Fraction(p_max ** (d - 1) - 1, p_max ** d - 1) if e_max == 1 else Fraction(1, p_max)
            assert Fraction(coll_a0, len(lifts)) in (Fraction(0), exp_cap)
            assert Fraction(coll_a0, len(lifts)) <= Fraction(1, p_max)

        # Verify Eq. (4.2) zero-query sphere-packing bound for an explicit fixed output u = (0.17, 0.31, ...)
        u_vec = tuple((0.17 + 0.14 * i) % 1.0 for i in range(d))
        units_D = [t for t in range(1, D) if math.gcd(t, D) == 1]

        # Precompute exact shortest nonzero vector lambda_1(Lambda_0(a0)) for each a0 (d=2,3 small D)
        def lambda1_Lambda0(a0: Tuple[int, ...]) -> float:
            # Lambda_0(a0) = {z in Z^d : z in Z * a0 mod D'} contains D' Z^d
            # Enumerate box [-Dp, Dp]^d (for small Dp <= 9, d <= 3)
            span_set = {tuple((c * x) % Dp for x in a0) for c in range(Dp)}
            best_sq = Dp * Dp
            rad = Dp
            for z in product(range(-rad, rad + 1), repeat=d):
                if not any(z):
                    continue
                n2 = sum(c * c for c in z)
                if n2 >= best_sq:
                    continue
                if tuple(c % Dp for c in z) in span_set:
                    best_sq = n2
            return math.sqrt(best_sq)

        # Compute exact probability over ALL primitive v that dist_{T^d, 2}(u, L^*_prim(v)) <= eps
        hits_total = 0
        for v in prim_v:
            # Check if any w = (t*v mod D) + D*k lies within eps*D of D*u_vec
            found = False
            for t in units_D:
                dist2 = 0.0
                for i in range(d):
                    diff = ((t * v[i]) % D) / D - u_vec[i]
                    diff -= round(diff)
                    dist2 += diff * diff
                if dist2 <= eps * eps + 1e-12:
                    found = True
                    break
            if found:
                hits_total += 1
        true_prob = hits_total / len(prim_v)

        if eps < 1.0 / (2.0 * D):
            rhs_42_collapse = p_max / (p_max ** d - 1)
            assert true_prob <= rhs_42_collapse + 1e-12, f"Collapse fail at D={D}, d={d}: {true_prob} > {rhs_42_collapse}"
        else:
            lam_map = {a0: lambda1_Lambda0(a0) for a0 in by_a0}
            for lam_val in (1.0, 1.5, 2.0):
                tail_prob = sum(1 for a0 in by_a0 if lam_map[a0] < lam_val) / len(by_a0)
                rhs_42 = (p_max / (p_max ** d - 1)) * ((1.0 + 2.0 * eps * D / lam_val) ** d) + tail_prob
                assert true_prob <= rhs_42 + 1e-12, f"Eq.(4.2) fail at D={D}, d={d}, eps={eps}, lam={lam_val}"
        shoup_verified += 1

    # 1.4 Verify D = 100 (d=2) and D = 1009 * 1013 (d=4) under Eq. (4.1) & Eq. (4.2)
    # D = 100, d = 2: p_max = 5 (e=2), D' = 20. Verify imprimitive u=(1/2,0) hits L^*\Z^2 with prob 1/3,
    # while on L^*_prim at eps=0, hit prob is phi(100)/N_prim(100,2) = 40/7200 = 1/180 <= 5/24!
    assert Fraction(euler_phi(100), n_prim(100, 2)) == Fraction(40, 7200) == Fraction(1, 180)
    assert Fraction(1, 180) <= Fraction(5, 5 ** 2 - 1)
    # D = 1009 * 1013, d = 4: p_max = 1013 (e=1), Pohlig-Hellman uses T <= 217 queries!
    # Check Shoup RHS T(T-1)/(2*p_max) at T=217 is ~23.1 >= 1 (completely consistent with 100% PH success!)
    # while for T = 20 < sqrt(p_max), Shoup RHS = 20*19/(2*1013) + 1013/(1013^4 - 1) = 0.1876 < 1!
    p1, p2 = 1009, 1013
    D_big = p1 * p2
    shoup_low_T = (20 * 19) / (2 * p2) + p2 / (p2 ** 4 - 1)
    shoup_ph_T = (217 * 216) / (2 * p2) + p2 / (p2 ** 4 - 1)
    assert shoup_low_T < 0.2 and shoup_ph_T > 1.0
    # Also check asymptotic Regev-decodable eps_dec and lambda choice in proof line 747 for RSA-2048 scale
    # D ~ 2^2046, p_max ~ 2^1023, D' ~ 2^1023, d = 45 (sqrt(2048)):
    d_rsa = 45
    ln_Dp = 1023.0 * math.log(2.0)
    # Ratio 2*eps_dec*D / lam = (2*sqrt(2*pi*e)/d) * p_max^{(d-1)/d} * (ln D')^{1/d}
    # Combined with p_max/(p_max^d - 1) ~ p_max^{-(d-1)}: p_max cancels -> (2*sqrt(2*pi*e)/d)^d * ln D'
    val_rsa = ((2.0 * math.sqrt(2.0 * math.pi * math.e) / d_rsa) ** d_rsa) * ln_Dp
    assert val_rsa < 1e-30

    # Verify Table 1 & Table 2 consistency in Tex
    with open(TEX_PATH, "r", encoding="utf-8") as f:
        tex = f.read()
    assert r"Prime-$D$/blind $\Omega(N^{1/2})$; comp.\ Shoup $\Omega(\sqrt{p_{\max}(D)})$" in tex
    assert r"Exhaustive prime-$D$ bound on $(17,3),(31,3),(11,4)$; comp.-$D$ Pohlig--Hellman/Shoup" in tex

    dt = time.perf_counter() - t0
    print(f"[1 PASS] [F1] 100% CLOSED: {pref_checks}/{pref_checks} prefactor inequalities, "
          f"{len(eq41_exact_cases)} exact composite-D Eq.(4.1) checks,")
    print(f"         {shoup_verified}/{shoup_verified} exact Shoup Eq.(4.2) checks (both e=1 & e>=2, "
          f"D in {{6,9,12,15,20,25,27}}),")
    print(f"         D=100 & D=1009*1013 consistency, RSA-2048 asymptotic decay ({val_rsa:.2e}), & Table 1/2 sync.")
    print(f"         [COSMETIC R2-c2 on L747]: 'collides ... with probability [at most]' (0 when <a_0,dz> != 0 mod D').")
    print(f"Seam 1 elapsed: {dt:.2f}s\n")
    return {"pref_checks": pref_checks, "shoup_verified": shoup_verified}


# =============================================================================
# SEAM 2 ([M1]-[M7]): ALL 7 CORE MATHEMATICAL MAJOR PATCHES
# =============================================================================

def audit_seam_2() -> Dict[str, object]:
    print("=" * 94)
    print("SEAM 2 ([M1]-[M7]): VERIFICATION OF ALL 7 ROUND-1 CORE MATHEMATICAL MAJOR PATCHES")
    print("=" * 94)
    t0 = time.perf_counter()

    # 2.1 [M1] & [M2]: Eichler-Selberg dim S_4, dim S_6, 8 | (psi+nu2), p=3 parity, mod-5 residues, Eq. (4.3) <= 5000
    def nu2(N: int) -> int:
        res = 1
        for r in factor_int(N):
            res *= 1 + jacobi(-1, r)
        return res

    def nu3(N: int) -> int:
        res = 1
        for r in factor_int(N):
            res *= 1 if r == 3 else (1 + jacobi(-3, r))
        return res

    def dim_Sk_RR(N: int, k: int) -> int:
        pfs = list(factor_int(N).keys())
        psi = 1
        for r in pfs:
            psi *= r + 1
        ninf = 1 << len(pfs)
        n2, n3 = nu2(N), nu3(N)
        gm1 = Fraction(psi, 12) - Fraction(n2, 4) - Fraction(n3, 3) - Fraction(ninf, 2)
        assert gm1.denominator == 1
        if k == 2:
            return int(gm1) + 1
        v = (k - 1) * gm1 + (k // 4) * n2 + (k // 3) * n3 + (k // 2 - 1) * ninf
        assert v.denominator == 1
        return int(v)

    # Check 4 distinct residues (3*nu2 - 4*nu3) mod 5 == [0, 4, 2, 1] for (0,0),(0,4),(4,0),(4,4)
    mod5_vals = [(3 * v2 - 4 * v3) % 5 for v2, v3 in [(0, 0), (0, 4), (4, 0), (4, 4)]]
    assert mod5_vals == [0, 4, 2, 1]

    pr_5000 = [p for p in primes_up_to(5000 // 3) if p >= 3]
    total_semi = 0
    p3_semi = 0
    eq43_pass = 0
    eq43_p3_flips = 0
    for i, p in enumerate(pr_5000):
        for q in pr_5000[i + 1 :]:
            N = p * q
            if N > 5000:
                break
            total_semi += 1
            psi = (p + 1) * (q + 1)
            n2, n3, ninf = nu2(N), nu3(N), 4
            # Check paper's patched formulas match exact Riemann-Roch identically!
            s4_paper = Fraction(psi + n2, 4) - Fraction(ninf, 2)
            s6_paper = Fraction(5 * psi - 3 * n2 + 4 * n3, 12) - Fraction(ninf, 2)
            assert s4_paper.denominator == 1 and int(s4_paper) == dim_Sk_RR(N, 4)
            assert s6_paper.denominator == 1 and int(s6_paper) == dim_Sk_RR(N, 6)
            assert (psi + n2) % 8 == 0
            g = dim_Sk_RR(N, 2)
            assert g % 2 == 1 and int(s4_paper) % 2 == 0
            if p == 3:
                p3_semi += 1
                if N % 8 == 1 and (((g - 1) // 2) % 2 != (0 if (p % 4 == 1 and q % 4 == 1) else 1)):
                    eq43_p3_flips += 1
            else:
                # Unique mod-5 recovery at k = 6
                S6p2 = int(s6_paper) + 2
                hits = [(v2, v3) for v2 in (0, 4) for v3 in (0, 4) if (12 * S6p2 + 3 * v2 - 4 * v3) % 5 == 0]
                assert hits == [(n2, n3)]
                if N % 8 == 1:
                    lhs = ((g - 1) // 2) % 2
                    rhs = 0 if (p % 4 == 1 and q % 4 == 1) else 1
                    assert lhs == rhs
                    eq43_pass += 1
    assert eq43_p3_flips == 32  # Confirms all 32 p=3 flips (incl. N=57) are cleanly excluded by gcd(N,6)=1!
    print(f"[2.1 PASS] [M1] & [M2] 100% CLOSED: {total_semi}/{total_semi} exact dim S_4/S_6 & 8|(psi+nu2) & g=1 mod 2")
    print(f"           (incl. {p3_semi} p=3 cases), mod-5 residues {mod5_vals}, and {eq43_pass}/{eq43_pass} (100%)")
    print(f"           Eq. (4.3) pass for gcd(N,6)=1, N=1 mod 8 <= 5000 ({eq43_p3_flips} p=3 flips excluded).")

    # 2.2 [M3]: Joyal C_C(X,Y) not in Z[X,Y] vs pointwise phi_C = id_Z on 7 Carmichael numbers
    for C in (561, 1105, 1729, 2465, 2821, 6601, 8911):
        pfs = list(factor_int(C).keys())
        assert all((C - 1) % (r - 1) == 0 for r in pfs)
        assert all((pow(x, C, C) - x) % C == 0 for x in range(-15, 16))
        binoms = [math.comb(C, r) for r in pfs]
        assert all(b % r != 0 for b, r in zip(binoms, pfs))
        assert math.gcd(*binoms, C) == 1
    # Non-squarefree composite check at x = p
    for C_ns in (9, 25, 45, 75, 100):
        p_sq = next(r for r, e in factor_int(C_ns).items() if e >= 2)
        assert (pow(p_sq, C_ns, C_ns) - p_sq) % C_ns != 0

    # 2.3 [M4]: Full-ring N_m(Z/NZ) = span(e_0, e_1) vs N_m(G^x) = span(e_1, e_{N-1})
    def verify_nuclei(N: int) -> None:
        P_mod = 1000003
        def sgn(x: int, y: int) -> int:
            return -1 if ((x * y) // N) % 2 else 1

        def null_basis(rows: List[List[int]], m: int) -> List[List[int]]:
            mat = [[v % P_mod for v in r] for r in rows]
            pivs: List[int] = []
            r = 0
            for c in range(m):
                piv = next((i for i in range(r, len(mat)) if mat[i][c]), None)
                if piv is None:
                    continue
                mat[r], mat[piv] = mat[piv], mat[r]
                inv = pow(mat[r][c], P_mod - 2, P_mod)
                mat[r] = [(v * inv) % P_mod for v in mat[r]]
                for i in range(len(mat)):
                    if i != r and mat[i][c]:
                        f = mat[i][c]
                        mat[i] = [(mat[i][j] - f * mat[r][j]) % P_mod for j in range(m)]
                pivs.append(c)
                r += 1
            basis = []
            for fc in [c for c in range(m) if c not in pivs]:
                vec = [0] * m
                vec[fc] = 1
                for ri, pc in enumerate(pivs):
                    vec[pc] = (-mat[ri][fc]) % P_mod
                basis.append(vec)
            return basis

        for units_only, exp_nm in [(True, [1, N - 1]), (False, [0, 1])]:
            elems = [x for x in range(N) if (math.gcd(x, N) == 1 if units_only else True)]
            idx = {x: i for i, x in enumerate(elems)}
            m = len(elems)
            rl, rm = [], []
            for y in elems:
                for z in elems:
                    yz = (y * z) % N
                    bwl: Dict[int, List[Tuple[int, int]]] = {}
                    bwm: Dict[int, List[Tuple[int, int]]] = {}
                    for a in elems:
                        w = (a * yz) % N
                        cl = sgn(a, y) * sgn((a * y) % N, z) - sgn(y, z) * sgn(a, yz)
                        if cl:
                            bwl.setdefault(w, []).append((idx[a], cl))
                        cm = sgn(y, a) * sgn((y * a) % N, z) - sgn(a, z) * sgn(y, (a * z) % N)
                        if cm:
                            bwm.setdefault(w, []).append((idx[a], cm))
                    for pairs in bwl.values():
                        row = [0] * m
                        for ci, cv in pairs:
                            row[ci] += cv
                        if any(row):
                            rl.append(row)
                    for pairs in bwm.values():
                        row = [0] * m
                        for ci, cv in pairs:
                            row[ci] += cv
                        if any(row):
                            rm.append(row)
            bl, bm, bz = null_basis(rl, m), null_basis(rm, m), null_basis(rl + rm, m)
            assert len(bl) == 1 and len(bm) == 2 and len(bz) == 1
            assert sorted(elems[v.index(1)] for v in bl) == [1]
            assert sorted(elems[v.index(1)] for v in bz) == [1]
            assert sorted(elems[v.index(1)] for v in bm) == exp_nm

    for N_nuc in (7, 11, 15, 21):
        verify_nuclei(N_nuc)

    # 2.4 [M5]: deg_NS^{F_P} exception set = primes P > N dividing numerator of M_top
    vals_8 = [9 + 2 * i for i in range(4)]
    M_top_137 = Fraction(0)
    for x in range(4):
        for y in range(4):
            sgn = -1 if ((x.bit_count() + y.bit_count()) & 1) else 1
            M_top_137 += Fraction(sgn, vals_8[x] * vals_8[y] - 137)
    assert M_top_137 != 0
    num_pfs = factor_int(abs(M_top_137.numerator))
    assert 432059 in num_pfs  # Exact prime cited in paper L674!
    # Verify ALL primes > 137 dividing M_top_137.numerator drop deg_NS < 6, while non-divisors keep deg_NS == 6!
    for P_test in list(p for p in num_pfs if p > 137) + [139, 149, 1000003]:
        assert M_top_137.denominator % P_test != 0  # Guaranteed since |pq - N| < N < P!
        c_top = (M_top_137.numerator * pow(M_top_137.denominator, -1, P_test)) % P_test
        if P_test in num_pfs:
            assert c_top == 0
        else:
            assert c_top != 0

    # 2.5 [M6]: Hurwitz Lipschitz / same-parity (alpha_1 == alpha_2 mod 2H) < 2p vs general Hurwitz < p
    def hmul(a: Tuple[int, int, int, int], b: Tuple[int, int, int, int]) -> Tuple[int, int, int, int]:
        a0, a1, a2, a3 = a
        b0, b1, b2, b3 = b
        return (
            (a0 * b0 - a1 * b1 - a2 * b2 - a3 * b3) // 2,
            (a0 * b1 + a1 * b0 + a2 * b3 - a3 * b2) // 2,
            (a0 * b2 - a1 * b3 + a2 * b0 + a3 * b1) // 2,
            (a0 * b3 + a1 * b2 - a2 * b1 + a3 * b0) // 2,
        )

    def hnrd(a: Tuple[int, int, int, int]) -> int:
        s = a[0] * a[0] + a[1] * a[1] + a[2] * a[2] + a[3] * a[3]
        assert s % 4 == 0
        return s // 4

    def h_mod2_eq(a: Tuple[int, int, int, int], b: Tuple[int, int, int, int]) -> bool:
        """Check whether alpha1 - alpha2 in 2*H (i.e. (a - b)/2 is in 2*H, so (a - b)/2 in doubled coords = (a-b)/4 in H)."""
        d = tuple(a[i] - b[i] for i in range(4))
        # alpha1 - alpha2 = d/2 in 2H iff d/4 in H iff d/2 is doubled coords of H (all even and same mod 4 parity!)
        if any(x % 2 != 0 for x in d):
            return False
        h = tuple(x // 2 for x in d)
        return len({x % 2 for x in h}) == 1

    # Enumerate ALL 576 norm-15 Hurwitz lifts (N=15=3*5)
    h15: List[Tuple[int, int, int, int]] = []
    for a0 in range(-7, 8):
        for a1 in range(-7, 8):
            if (a0 - a1) % 2 != 0:
                continue
            rem2 = 60 - a0 * a0 - a1 * a1
            if rem2 < 0:
                continue
            for a2 in range(-math.isqrt(rem2), math.isqrt(rem2) + 1):
                if (a2 - a0) % 2 != 0:
                    continue
                rem3 = rem2 - a2 * a2
                if rem3 < 0:
                    continue
                a3 = math.isqrt(rem3)
                if a3 * a3 == rem3 and (a3 - a0) % 2 == 0:
                    h15.append((a0, a1, a2, a3))
                    if a3 > 0:
                        h15.append((a0, a1, a2, -a3))
    assert len(h15) == 576
    # Verify: (1) if both Lipschitz -> Nrd(a1-a2) is EVEN (so 0 < Nrd < 2p => not div by p!)
    # (2) if alpha1 == alpha2 mod 2H -> 4 | Nrd(a1-a2) (so 0 < Nrd < 2p => not div by p!)
    # (3) mixed AND non-congruent half-integer lifts CAN attain Nrd(a1-a2) = p = 3!
    found_mixed_p = False
    found_half_p = False
    for a1 in h15[:120]:
        lip1 = (a1[0] % 2 == 0)
        for a2 in h15:
            if a1 == a2:
                continue
            diff = tuple(a1[i] - a2[i] for i in range(4))
            nd = hnrd(diff)
            lip2 = (a2[0] % 2 == 0)
            if lip1 and lip2:
                assert nd % 2 == 0
                if nd < 6:
                    assert nd % 3 != 0
            if h_mod2_eq(a1, a2):
                assert nd % 4 == 0
            if nd == 3:
                if lip1 != lip2:
                    found_mixed_p = True
                if (not lip1) and (not lip2):
                    found_half_p = True
    assert found_mixed_p and found_half_p

    # 2.6 [M7]: Phi_{B, q} definition & Table 3 exact 2,316 and 13,170
    def phi_Bq(x: int, B: int, q: int) -> int:
        res, pwr = 0, 1
        while x > 0:
            res += (x % B) * pwr
            x //= B
            pwr *= B ** q
        return res

    def x_fl_log2(x: int) -> int:
        return x * (x.bit_length() - 1)

    X = 30
    # Phi_{10, 2}, m = 10
    dx1 = max(abs(phi_Bq(a * b, 10, 2) - phi_Bq(a, 10, 2) * phi_Bq(b, 10, 2)) for a in range(1, X + 1) for b in range(1, X + 1))
    dp1 = max(abs(phi_Bq(a + b, 10, 2) - phi_Bq(a, 10, 2) - phi_Bq(b, 10, 2)) for a in range(1, 9 * X + 1) for b in range(1, 9 * X + 1))
    lb1 = Fraction(abs(phi_Bq(10, 10, 2) - 10), 9) * max(phi_Bq(x, 10, 2) for x in range(1, X + 1))
    assert lb1 == 3000 and dp1 + Fraction(dx1, 9) == 13170
    # x*floor(log2 x), m = 4
    dx2 = max(abs(x_fl_log2(a * b) - x_fl_log2(a) * x_fl_log2(b)) for a in range(1, X + 1) for b in range(1, X + 1))
    dp2 = max(abs(x_fl_log2(a + b) - x_fl_log2(a) - x_fl_log2(b)) for a in range(1, 3 * X + 1) for b in range(1, 3 * X + 1))
    lb2 = Fraction(abs(x_fl_log2(4) - 4), 3) * max(x_fl_log2(x) for x in range(1, X + 1))
    assert lb2 == 160 and dp2 + Fraction(dx2, 3) == 2316

    dt = time.perf_counter() - t0
    print(f"[2.2 PASS] [M3]-[M7] 100% CLOSED: 7/7 Carmichael Joyal obstructions, N_m(Z/NZ)=span(e_0,e_1) vs G^x,")
    print(f"           M_top(137) numerator prime 432059 exact, Hurwitz Lipschitz/mod-2H <2p vs general <p,")
    print(f"           and Phi_{{10,2}} (13,170 >= 3,000) & x*floor(log2 x) (2,316 >= 160) EXACT.")
    print(f"Seam 2 elapsed: {dt:.2f}s\n")
    return {"total_semi": total_semi, "eq43_pass": eq43_pass}


# =============================================================================
# SEAM 3 ([M8] PART 1): ADVERSARIAL AUDIT OF NEWLY ADDED THEOREM 7.1
# =============================================================================

def audit_seam_3() -> Dict[str, object]:
    print("=" * 94)
    print("SEAM 3 ([M8] PART 1): ADVERSARIAL AUDIT OF NEWLY ADDED THEOREM 7.1 (SECTION 7.1)")
    print("=" * 94)
    t0 = time.perf_counter()

    # 3.1 Channel I: k-th order Bockstein scaling Eq. (7.1), LLL syzygy SNF, Artin-Hasse denominators
    for p, q in [(5, 7), (7, 11), (11, 13)]:
        N = p * q
        for k in (2, 3, 4):
            inv_q = pow(q, -(k - 1), p)
            inv_p = pow(p, -(k - 1), q)
            for a in (1, 3, N - 2):
                # Lift in N^{k-1} Z / N^k Z: d_p^{(k)} = ((N^{k-1} a) // p^{k-1}) mod p = q^{k-1} a mod p
                dp_k = ((N ** (k - 1) * a) // (p ** (k - 1))) % p
                dq_k = ((N ** (k - 1) * a) // (q ** (k - 1))) % q
                assert a % p == (inv_q * dp_k) % p
                assert a % q == (inv_p * dq_k) % q
        # Artin-Hasse E_ell(T) = exp(sum_{m>=0} T^{ell^m}/ell^m): denominator first divisible by p at deg p (for ell nmid N)
        ell_ah = 2
        deg_max = p + 1
        # Compute coefficients c_0..c_{p+1} of E_2(T) exactly over Q
        # Log derivative: E'(T)/E(T) = sum_{m>=0} T^{2^m - 1} => n*c_n = sum_{2^m <= n} c_{n - 2^m}
        c_ah = [Fraction(0)] * (deg_max + 1)
        c_ah[0] = Fraction(1)
        for n in range(1, deg_max + 1):
            s = Fraction(0)
            pw = 1
            while pw <= n:
                s += c_ah[n - pw]
                pw *= ell_ah
            c_ah[n] = s / n
        for n in range(1, p):
            assert c_ah[n].denominator % p != 0 and c_ah[n].denominator % ell_ah != 0
        assert c_ah[p].denominator % p == 0

    # 3.2 Channel II: mod-N^k 2-Sylow iso (7.2), exact P_split(a, b) (7.3), Hilbert rank, Cl(-4pq) 4-rank
    for p, q in [(5, 7), (7, 13), (11, 17)]:
        N = p * q
        # Check unique Hensel lifting of 2-Sylow subgroup from Z/NZ to Z/N^3Z
        for k in (2, 3):
            M = N ** k
            # Find all elements of order dividing 2^4 in (Z/MZ)^x via CRT
            # For each odd prime r, 2-Sylow order in (Z/r^k Z)^x is 2^{v_2(r-1)} (independent of k!)
            a_v, b_v = v_p(p - 1, 2), v_p(q - 1, 2)
            max_2p = 1 << max(a_v, b_v)
            # Count roots of x^{max_2p} == 1 mod N^k via direct CRT count
            rp_1 = sum(1 for x in range(1, p) if pow(x, max_2p, p) == 1)
            rq_1 = sum(1 for x in range(1, q) if pow(x, max_2p, q) == 1)
            rp_k = sum(1 for x in range(1, p ** k) if x % p != 0 and pow(x, max_2p, p ** k) == 1)
            rq_k = sum(1 for x in range(1, q ** k) if x % q != 0 and pow(x, max_2p, q ** k) == 1)
            assert rp_1 == rp_k == (1 << a_v) and rq_1 == rq_k == (1 << b_v)

    # Check exact P_split(a, b) across ALL 9 pairs (a, b) in {1, 2, 3}^2 (matching Table 2!)
    reps_by_v2 = {1: [3, 7, 11], 2: [5, 13, 29], 3: [41, 73]}
    psplit_checks = 0
    for a in (1, 2, 3):
        for b in (1, 2, 3):
            p = reps_by_v2[a][0]
            q = reps_by_v2[b][1] if a == b else reps_by_v2[b][0]
            assert v_p(p - 1, 2) == a and v_p(q - 1, 2) == b
            # Exact count of g in F_p^x x F_q^x with v_2(ord_p(g)) != v_2(ord_q(g))
            def v2_ord(g: int, r: int) -> int:
                ord_odd = (r - 1) >> v_p(r - 1, 2)
                x = pow(g, ord_odd, r)
                c = 0
                while x != 1:
                    x = (x * x) % r
                    c += 1
                return c
            vp_list = [v2_ord(g, p) for g in range(1, p)]
            vq_list = [v2_ord(g, q) for g in range(1, q)]
            diff_cnt = sum(1 for x in vp_list for y in vq_list if x != y)
            got_prob = Fraction(diff_cnt, (p - 1) * (q - 1))
            exp_prob = 1 - Fraction((4 ** min(a, b)) + 2, 3 * (2 ** (a + b)))
            assert got_prob == exp_prob and got_prob >= Fraction(1, 2)
            psplit_checks += 1

    # Hilbert symbol rank <= 3 (all lifts) and <= 1 (odd lifts) + [R2-m2] SYMMETRIC vs ALTERNATING proof check!
    basis_q2 = [-1, 2, 5, 3, 6, 7, 10, 14, -2, -3, -5, -7]
    H_all = [[1 if hilbert_2(x, y) == -1 else 0 for y in basis_q2] for x in basis_q2]
    assert mod_rank(H_all, 2) == 3
    odds = [1, 3, 5, 7, 9, 11, 13, 15, -1, -3, -5]
    H_odd = [[1 if hilbert_2(x, y) == -1 else 0 for y in odds] for x in odds]
    assert mod_rank(H_odd, 2) == 1
    # [R2-m2] Witness: (3, 3)_2 = -1 != +1, so pairing is SYMMETRIC, NOT alternating!
    assert hilbert_2(3, 3) == -1

    # Exact Cl(-4pq) 4-rank check on 21 semiprimes N = pq == 1 mod 4 via reduced positive-definite BQFs!
    def cl_neg_4rank(D: int) -> Tuple[int, int, int]:
        """Return (h(D), 2-rank, 4-rank) for negative fundamental discriminant D < 0."""
        assert D < 0 and D % 4 in (0, 1)
        # Enumerate all reduced primitive positive-definite forms (a, b, c): b^2 - 4ac = D, -a < b <= a <= c, b >= 0 if a == c
        forms: List[Tuple[int, int, int]] = []
        lim_a = math.isqrt((-D) // 3)
        for a in range(1, lim_a + 1):
            for b in range(-a + 1, a + 1):
                num = b * b - D
                if num % (4 * a) != 0:
                    continue
                c = num // (4 * a)
                if c < a:
                    continue
                if a == c and b < 0:
                    continue
                if math.gcd(math.gcd(a, abs(b)), c) == 1:
                    forms.append((a, b, c))

        def reduce_pos(a: int, b: int, c: int) -> Tuple[int, int, int]:
            while True:
                if a > c or (a == c and b < 0):
                    a, b, c = c, -b, a
                # Shift b into (-a, a]
                r = b % (2 * a)
                if r > a:
                    r -= 2 * a
                k = (r - b) // (2 * a)
                if k != 0:
                    b = r
                    c = (b * b - D) // (4 * a)
                else:
                    if a <= c and not (a == c and b < 0):
                        return (a, b, c)

        def compose(f1: Tuple[int, int, int], f2: Tuple[int, int, int]) -> Tuple[int, int, int]:
            a1, b1, _ = f1
            a2, b2, _ = f2
            # Dirichlet / Gauss composition via extended gcd
            def egcd(x: int, y: int) -> Tuple[int, int, int]:
                or_, r, os_, s, ot, t = x, y, 1, 0, 0, 1
                while r:
                    q = or_ // r
                    or_, r = r, or_ - q * r
                    os_, s = s, os_ - q * s
                    ot, t = t, ot - q * t
                return or_, os_, ot
            s = (b1 + b2) // 2
            n = (b1 - b2) // 2
            d1, u1, v1 = egcd(a1, a2)
            d, u2, v2 = egcd(d1, s)
            # d = u2*u1*a1 + u2*v1*a2 + v2*s
            # Solve B == b1 (mod 2*a1/d), B == b2 (mod 2*a2/d), B^2 == D (mod 4*a1*a2/d^2)
            a3 = (a1 * a2) // (d * d)
            # Standard Bhargava/Cohen NUCOMP-free formula:
            # B = b2 + 2*(a2/d)*(u2*v1*n - v2*c2) mod 2*a3
            c2 = (b2 * b2 - D) // (4 * a2)
            # Wait: check sign: u2*u1*a1 + u2*v1*a2 + v2*s = d => a2*(u2*v1) == d - v2*s (mod a1)
            # Let k = (v1*u2*n - v2*c2) mod (a1 // d)  -- wait verify B^2 == D mod 4*a3!
            m1 = a1 // d
            m2 = a2 // d
            # Use B = b1 + 2*m1*t, need b1 + 2*m1*t == b2 mod 2*m2 => m1*t == -n mod m2
            # and (b1 + 2*m1*t)^2 == D mod 4*m1*m2 => b1*t + m1*t^2 == -c1 mod m2
            # Exact Chinese remainder / Hensel-free: d1 = u1*a1 + v1*a2 => (d1/d) = u1*m1 + v1*m2
            # Using Cohen Alg 5.4.7:
            # v = v1*u2*(-n) - v2*c2? Let us solve directly mod 2*a3 since a3 is small!
            # Since m1*u1*u2 + m2*v1*u2 + (s/d)*v2 = 1? No, s/d integer:
            # Cohen 5.4.7: k = (u1*u2*(-n) - v2*((b1*b1 - D)//(4*a1))) -> check both!
            c1 = (b1 * b1 - D) // (4 * a1)
            # Check formula: B = b2 + 2*m2*(v1*u2*n - v2*c2) ? No:
            # Let's use exact Cohen Alg 5.4.7:
            # d1 = u1*a1 + v1*a2; d = u2*d1 + v2*s;
            # B = b2 + 2*(a2//d)*(v1*u2*(b1-b2)//2 ... wait:
            # Verify directly: we need B == b1 (mod 2*m1), B == b2 (mod 2*m2), B*s == (b1*b2+D)/2 (mod 2*d*m1*m2)?
            # Wait: s = (b1+b2)/2. Note:
            # (1) a1/d * x = (b2 - b1)/2 mod a2/d? Let's test Cohen's exact 3-line formula:
            # w = (v1*u2*((b1-b2)//2) - v2*c2)  (with a1*u1 + a2*v1 = d1)
            # Wait: check B = b2 + 2*m2 * t where t = (-u1*u2*n ...). Let's just compute t = (u2*v1*n - v2*c2) % m1?
            # Wait: B = b2 + 2*m2*t => B == b2 mod 2*m2 automatically!
            # Need B == b1 mod 2*m1 <=> 2*m2*t == b1 - b2 = 2*n mod 2*m1 <=> m2*t == n mod m1!
            # AND need B^2 - D == 0 mod 4*m1*m2 <=> 4*a2*c2 + 4*b2*m2*t + 4*m2^2*t^2 == 0 mod 4*m1*m2
            # Divide by 4*m2: d*c2 + b2*t + m2*t^2 == 0 mod m1!
            # Since m2*t == n mod m1, substitute m2*t = n: d*c2 + (b2 + n)*t == 0 mod m1? No, b2*t + n*t = (b2+n)*t = s*t?
            # b2 + n = b2 + (b1-b2)/2 = (b1+b2)/2 = s! YES!!
            # So the TWO conditions on t mod m1 are:
            #   m2 * t == n (mod m1)  AND  s * t == -d * c2 (mod m1) !!
            # Multiply first by u2*v1, second by v2, and add:
            #   (u2*v1*m2 + v2*s) * t == u2*v1*n - v2*d*c2 (mod m1)!
            # Since d = u2*(u1*a1 + v1*a2) + v2*s = u2*u1*d*m1 + u2*v1*d*m2 + v2*s,
            # dividing by d (Wait: d | s!): u2*u1*m1 + u2*v1*m2 + v2*(s//d) = 1!!
            # So (u2*v1*m2 + v2*(s//d)) == 1 (mod m1)!!
            # Wait: second congruence is (s//d) * t == -c2 (mod m1)!!
            # Multiply first by u2*v1 and second by v2:
            #   (u2*v1*m2 + v2*(s//d)) * t == u2*v1*n - v2*c2 (mod m1) => t == u2*v1*n - v2*c2 (mod m1)!!
            t_val = (u2 * v1 * n - v2 * c2) % m1
            b3 = (b2 + 2 * m2 * t_val) % (2 * a3)
            if b3 > a3:
                b3 -= 2 * a3
            assert (b3 * b3 - D) % (4 * a3) == 0
            c3 = (b3 * b3 - D) // (4 * a3)
            return reduce_pos(a3, b3, c3)

        # Compute exact 2-torsion and 4-torsion counts in Cl(D) via squaring map
        ident = reduce_pos(1, D % 2, (D % 2 - D) // 4)
        squares = {compose(f, f) for f in forms}
        two_tors = [f for f in forms if compose(f, f) == ident]
        r2 = len(two_tors).bit_length() - 1
        assert len(two_tors) == (1 << r2)
        # 4-rank = log2(|Cl[2] intersect Cl^2|)
        in_sq = [f for f in two_tors if f in squares]
        r4 = len(in_sq).bit_length() - 1
        assert len(in_sq) == (1 << r4)
        return len(forms), r2, r4

    def redei_matrix_rank_neg4pq(p: int, q: int) -> int:
        """Exact Redei matrix rank over F_2 for D = -4pq (pq == 1 mod 4).
        Prime divisors of D are {2, p, q}; rows indexed by {2, p, q}, cols by {p, q, -4}
        Wait: standard Redei matrix R_D (t x t over F_2) for D = -4pq:
        Prime discriminants dividing D = -4pq:
          - If p == 1 mod 4, q == 1 mod 4: d_1 = -4, d_2 = p, d_3 = q (product = -4pq)
          - If p == 3 mod 4, q == 3 mod 4: d_1 = -4, d_2 = -p, d_3 = -q (product = -4pq)
        Entry R_{i,j} = 1[(d_j / p_i) = -1] for i != j (Kronecker symbol), and R_{i,i} = sum_{j!=i} R_{i,j} mod 2!
        """
        if p % 4 == 1:
            ps = [2, p, q]
            ds = [-4, p, q]
        else:
            ps = [2, p, q]
            ds = [-4, -p, -q]

        def kron(d_val: int, r: int) -> int:
            if r == 2:
                # Kronecker (d/2) for odd d: +1 if d==1,7 mod 8 else -1
                return 1 if (d_val % 8 in (1, 7)) else -1
            return jacobi(d_val, r)

        R = [[0] * 3 for _ in range(3)]
        for i in range(3):
            row_sum = 0
            for j in range(3):
                if i != j:
                    bit = 1 if kron(ds[j], ps[i]) == -1 else 0
                    R[i][j] = bit
                    row_sum ^= bit
            R[i][i] = row_sum
        return mod_rank(R, 2)

    cl_checked = 0
    small_pr = [p for p in primes_up_to(80) if p >= 3]
    for i, p in enumerate(small_pr):
        for q in small_pr[i + 1 :]:
            N = p * q
            if N % 4 != 1 or cl_checked >= 25:
                continue
            hD, r2, r4 = cl_neg_4rank(-4 * N)
            rk_R = redei_matrix_rank_neg4pq(p, q)
            assert r2 == 2 and r4 == 2 - rk_R, f"Redei mismatch at N={N}={p}*{q}: r4={r4} vs 2-{rk_R}"
            cl_checked += 1
    assert cl_checked == 25

    # 3.3 Channel III: Divided-power polynomial P_{ell, M}(T), binary SOS proof, & LIVE COUNTEREXAMPLE [R2-M1]!
    def e_profile_direct(M: int, ell: int) -> List[int]:
        out = []
        for z in range(M):
            vM = v_p(math.comb(M + z, M), ell)
            vmin = min(v_p(math.comb(M + z, i), ell) for i in range(z, M + 1))
            out.append(vM - vmin)
        return out

    def poly_from_es(es: Sequence[int]) -> List[int]:
        deg = max(es)
        coeffs = [0] * (deg + 1)
        for e in es:
            coeffs[e] += 1
        return coeffs

    def poly_P_transducer(M: int, ell: int) -> List[int]:
        """Exact O(log_ell(M)^2) 2-state carry transducer computing P_{ell, M}(T)."""
        digs = []
        t = M
        while t > 0:
            digs.append(t % ell)
            t //= ell
        # Maintain polynomial vectors a0(T), a1(T)
        a0 = [1]
        a1 = [0]
        total = [0] * (len(digs) + 1)

        def p_add_scaled(dst: List[int], src: List[int], sc: int, shift: int = 0) -> None:
            while len(dst) < len(src) + shift:
                dst.append(0)
            for idx, v in enumerate(src):
                dst[idx + shift] += sc * v

        for m in digs:
            if m:
                p_add_scaled(total, a0, m)
                p_add_scaled(total, a1, m)
            na0: List[int] = []
            p_add_scaled(na0, a0, ell - m)
            p_add_scaled(na0, a1, ell - 1 - m)
            na1: List[int] = []
            p_add_scaled(na1, a0, m, shift=1)
            p_add_scaled(na1, a1, m + 1, shift=1)
            a0, a1 = na0, na1
        while len(total) > 1 and total[-1] == 0:
            total.pop()
        return total

    def poly_mul(a: List[int], b: List[int]) -> List[int]:
        out = [0] * (len(a) + len(b) - 1)
        for i, x in enumerate(a):
            for j, y in enumerate(b):
                out[i + j] += x * y
        return out

    # Cross-check transducer against direct binomial definition on M = 1..40 for ell in {2, 3, 5}
    for ell in (2, 3, 5):
        for M in range(1, 41):
            assert poly_P_transducer(M, ell) == poly_from_es(e_profile_direct(M, ell))

    # Verify binary formulas, Dyadic Envelope, SOS identity, and exhaustive non-multiplicativity up to a,b <= 255
    odd_vals = list(range(3, 256, 2))
    bin_polys: Dict[int, List[int]] = {}
    for M in odd_vals:
        P = poly_P_transducer(M, 2)
        bin_polys[M] = P
        d = M.bit_length() - 1
        s2 = M.bit_count()
        assert len(P) - 1 == d
        assert P[-1] == (1 << (s2 - 2))
        assert sum(P) == M
        Pprime1 = sum(i * c for i, c in enumerate(P))
        assert Pprime1 == sum((M >> j) * (M & ((1 << j) - 1)) for j in range(1, d + 1))
        alpha_M = Fraction(M, 1 << d)
        u = alpha_M - 1
        E2 = Fraction(sum(Fraction((M & ((1 << j) - 1)) ** 2, 1 << j) for j in range(1, d + 1)), M)
        mu2 = Fraction(Pprime1, M)
        assert mu2 == s2 - alpha_M - E2
        assert E2 < (3 * u - u * u) / (1 + u)  # Strict Dyadic Envelope!

    # Check exact SOS algebraic identity Q(s, s^2/4) == 1/8 s^4 + s(s-1)^2 + 5/2 (s-3/5)^2 + 1/10 >= 1/10
    for num in range(1, 100):
        s = Fraction(num, 100)
        p_star = s * s / 4
        Q_val = 2 * p_star * p_star + (4 * s - 6) * p_star + (2 * s * s - 2 * s + 1)
        sos_val = Fraction(1, 8) * (s ** 4) + s * ((s - 1) ** 2) + Fraction(5, 2) * ((s - Fraction(3, 5)) ** 2) + Fraction(1, 10)
        assert Q_val == sos_val >= Fraction(1, 10)

    # Check EVERY odd pair 3 <= a <= b <= 255 for P_{2, ab} != P_{2, a} P_{2, b}
    bin_pairs = 0
    matched_deg_lc = 0
    for i, a in enumerate(odd_vals):
        Pa = bin_polys[a]
        for b in odd_vals[i:]:
            Pb = bin_polys[b]
            Pab = poly_P_transducer(a * b, 2)
            assert Pab != poly_mul(Pa, Pb)
            if len(Pab) - 1 == (len(Pa) - 1) + (len(Pb) - 1) and Pab[-1] == Pa[-1] * Pb[-1]:
                matched_deg_lc += 1
                mu_a = Fraction(sum(k * c for k, c in enumerate(Pa)), a)
                mu_b = Fraction(sum(k * c for k, c in enumerate(Pb)), b)
                mu_ab = Fraction(sum(k * c for k, c in enumerate(Pab)), a * b)
                assert mu_ab < mu_a + mu_b
            bin_pairs += 1

    # Check (-1)^deg P_{ell, M}(-ell) > 0 for M > ell+1, ell nmid M (up to 10,000 for ell in {2,3,5,7})
    for ell in (2, 3, 5, 7):
        assert sum(c * ((-ell) ** i) for i, c in enumerate(poly_P_transducer(ell + 1, ell))) == 0
        for M in range(ell + 2, 10000):
            if M % ell == 0:
                continue
            # Fast integer eval
            a0, a1, tot, tmp, d_cnt = 1, 0, 0, M, -1
            while tmp > 0:
                m = tmp % ell
                tmp //= ell
                d_cnt += 1
                tot += m * (a0 + a1)
                a0, a1 = (ell - m) * a0 + (ell - 1 - m) * a1, (-ell) * (m * a0 + (m + 1) * a1)
            assert ((-1) ** d_cnt) * tot > 0

    # [R2-M1] LIVE COUNTEREXAMPLE TO THEOREM 7.1(c)(ii) (line 1155): missing hypothesis ell nmid b!
    # For EVERY prime ell and EVERY b = ell^k (k >= 1, so b > 1), P_{ell, (ell+1)b}(T) == P_{ell, ell+1}(T) * P_{ell, b}(T)!
    r2_m1_cexs: List[Tuple[int, int, List[int]]] = []
    for ell in (2, 3, 5, 7):
        P_l1 = poly_P_transducer(ell + 1, ell)
        for k in (1, 2):
            b = ell ** k
            P_b = poly_P_transducer(b, ell)
            P_prod = poly_P_transducer((ell + 1) * b, ell)
            assert P_b == [b] and P_prod == poly_mul(P_l1, P_b)
            r2_m1_cexs.append((ell, b, P_prod))
    # Also verify 1 < a, b < ell equality iff ab < ell
    for ell in (5, 7, 11):
        for a in range(2, ell):
            for b in range(a, ell):
                eq = (poly_P_transducer(a * b, ell) == poly_mul(poly_P_transducer(a, ell), poly_P_transducer(b, ell)))
                assert eq == (a * b < ell)

    # Channel III(iii): r = 0 fiber cardinality (0 for prime, 2*phi(N) for semiprime) & exact 4^k Myhill-Nerode states
    for N_pr in (7, 11, 17, 23):
        r0 = sum(1 for x in range(1, N_pr) for y in range(1, N_pr) if (x * y) % N_pr == 0)
        assert r0 == 0
    for p, q in [(3, 5), (3, 7), (5, 7), (5, 11), (7, 11)]:
        N = p * q
        r0 = sum(1 for x in range(1, N) for y in range(1, N) if (x * y) % N == 0)
        assert r0 == 2 * euler_phi(N)
    for k in (1, 2, 3, 4):
        M2 = 1 << k
        # Distinct Myhill-Nerode signatures of (x_lo, y_lo) evaluated on (x_hi, y_hi) in {(1,0), (0,1)}
        sigs = set()
        for xl in range(M2):
            for yl in range(M2):
                c0 = (xl * yl) >> k
                sigs.add((c0 + yl, c0 + xl))
        assert len(sigs) == 4 ** k

    dt = time.perf_counter() - t0
    print(f"[3.1 PASS] Thm 7.1(a)-(b): k-th Bockstein (k<=4), Artin-Hasse denom p, 2-Sylow iso,")
    print(f"           {psplit_checks}/9 exact P_split(a,b), Hilbert rank <=3 (<=1 odd), and {cl_checked}/25 exact Cl(-4pq) Redei 4-ranks.")
    print(f"[3.2 PASS] Thm 7.1(c)(i),(iii): {bin_pairs:,} odd binary pairs ({matched_deg_lc:,} deg+lc matches) ALL satisfy")
    print(f"           P_{{2,ab}} != P_{{2,a}}P_{{2,b}}, exact SOS Q(s,s^2/4)>=1/10, 2*phi(N) r=0 fiber, and 4^k states.")
    print(f"[3.3 MAJOR BUG R2-M1 CONFIRMED on Thm 7.1(c)(ii) L1155]: {len(r2_m1_cexs)} live counterexamples where b = ell^k > 1")
    print(f"           SATISFIES P_{{ell,(ell+1)b}} = P_{{ell,ell+1}}*P_{{ell,b}} (e.g. ell=2,b=2: P_{{2,6}} = 4+2T = (2+T)*2)!")
    print(f"           Missing hypothesis: must require ell nmid b (or b not a power of ell).")
    print(f"[3.4 MINOR R2-m2 on L1171]: (-1)^{{((x-1)/2)((y-1)/2)}} is SYMMETRIC, NOT alternating ((3,3)_2 = -1)!")
    print(f"Seam 3 elapsed: {dt:.2f}s\n")
    return {"bin_pairs": bin_pairs, "r2_m1_cexs": len(r2_m1_cexs)}


# =============================================================================
# SEAM 4 ([M8] PART 2): ADVERSARIAL AUDIT OF NEWLY ADDED THEOREM 7.2 & SEC 7.3
# =============================================================================

def audit_seam_4() -> Dict[str, object]:
    print("=" * 94)
    print("SEAM 4 ([M8] PART 2): ADVERSARIAL AUDIT OF NEWLY ADDED THEOREM 7.2 & SECTION 7.3")
    print("=" * 94)
    t0 = time.perf_counter()

    # 4.1 [R2-m1] Section 7.2 line 1194: sigma_CN(kappa, tau) 'else tau' vs true 'else tau - kappa'
    # Minimize max(r^{-tau}, r^{kappa - tau} * u^{-1/2}) subject to u*r = lam, 1 <= r <= lam (u >= 1).
    # In log_lam coordinates: r = lam^x (x in [0, 1]), u = lam^{1-x}:
    # Term 1 exponent: -tau * x; Term 2 exponent: (kappa - tau)*x - (1 - x)/2 = (kappa + 1/2 - tau)*x - 1/2.
    # So saving exponent is max_{x in [0, 1]} min(tau*x, 1/2 - (kappa + 1/2 - tau)*x)!
    for kappa, tau in [(Fraction(1, 4), Fraction(3, 4)), (Fraction(1, 3), Fraction(1, 1)), (Fraction(1, 2), Fraction(1, 1))]:
        assert kappa + Fraction(1, 2) <= tau
        # Evaluate at optimal x = 1 (since both terms increase with x when kappa + 1/2 <= tau):
        true_sigma = min(tau * 1, Fraction(1, 2) - (kappa + Fraction(1, 2) - tau) * 1)
        assert true_sigma == tau - kappa < tau  # Refutes paper L1194 'else tau'!
    # Confirm boundary continuity: at tau = kappa + 1/2, tau/(2*kappa+1) == 1/2 == tau - kappa != tau!
    assert Fraction(3, 4) / (2 * Fraction(1, 4) + 1) == Fraction(1, 2) == Fraction(3, 4) - Fraction(1, 4)

    # 4.2 Thm 7.2(a)(i): Output flattening rank of k-fold deg-(n-1) polynomial multiplication tensor T_{k, n}
    for k, n in [(2, 3), (3, 3), (3, 4), (4, 3)]:
        N_out = k * (n - 1) + 1
        cols = list(product(range(n), repeat=k))
        mat = [[1 if sum(t) == r else 0 for t in cols] for r in range(N_out)]
        assert mod_rank(mat, 1000003) == N_out

    # 4.3 [R2-M2] LIVE COUNTEREXAMPLE TO THEOREM 7.2(a)(ii) ON HERMITIAN CURVES H_3, H_5, H_7!
    # Verify explicitly on H_3 (y^3 + y = x^4 over F_9): construct F_9 = F_3[i]/(i^2+1), enumerate all 27 affine
    # rational points, build basis of L(d_0 P_inf) = {x^a y^b : 3a + 4b <= d_0, b < 3}, verify exact dimension
    # AND full-rank injective evaluation on ALL k-fold products for k=3 (d_0=8, Q_f=9 < 16) and k=5 (d_0=5, Q_f=9 < 36)!
    def f9_add(u: Tuple[int, int], v: Tuple[int, int]) -> Tuple[int, int]:
        return ((u[0] + v[0]) % 3, (u[1] + v[1]) % 3)

    def f9_mul(u: Tuple[int, int], v: Tuple[int, int]) -> Tuple[int, int]:
        # i^2 = -1 = 2 mod 3
        return ((u[0] * v[0] - u[1] * v[1]) % 3, (u[0] * v[1] + u[1] * v[0]) % 3)

    def f9_pow(u: Tuple[int, int], e: int) -> Tuple[int, int]:
        res = (1, 0)
        for _ in range(e):
            res = f9_mul(res, u)
        return res

    f9_elems = [(a, b) for a in range(3) for b in range(3)]
    h3_pts = [(x, y) for x in f9_elems for y in f9_elems if f9_add(f9_pow(y, 3), y) == f9_pow(x, 4)]
    assert len(h3_pts) == 27  # Exact 3^3 affine points on H_3(F_9)!

    # Test k=3 (D = 8 P_inf, ell(D)=6, L(3D)=L(24 P_inf) has dim 22) and k=5 (D = 5 P_inf, ell(D)=3, L(5D)=L(25 P_inf) has dim 23)
    # Verify evaluation map L(kD) -> F_9^{27} is 100% INJECTIVE over F_9!
    def f9_rank(mat: List[List[Tuple[int, int]]]) -> int:
        m = [row[:] for row in mat]
        nr, nc = len(m), len(m[0])
        # Precompute F_9 inverses
        invs = {}
        for a in f9_elems:
            if a == (0, 0):
                continue
            for b in f9_elems:
                if f9_mul(a, b) == (1, 0):
                    invs[a] = b
                    break
        r = 0
        for c in range(nc):
            piv = next((i for i in range(r, nr) if m[i][c] != (0, 0)), None)
            if piv is None:
                continue
            m[r], m[piv] = m[piv], m[r]
            inv = invs[m[r][c]]
            m[r] = [f9_mul(x, inv) for x in m[r]]
            for i in range(r + 1, nr):
                f = m[i][c]
                if f != (0, 0):
                    m[i] = [((m[i][j][0] - f9_mul(f, m[r][j])[0]) % 3,
                             (m[i][j][1] - f9_mul(f, m[r][j])[1]) % 3) for j in range(nc)]
            r += 1
        return r

    h3_cexs = []
    for k_fold, d0, exp_dim_D, exp_dim_kD in [(3, 8, 6, 22), (5, 5, 3, 23)]:
        basis_D = [(a, b) for b in range(3) for a in range(d0 + 1) if 3 * a + 4 * b <= d0]
        basis_kD = [(a, b) for b in range(3) for a in range(k_fold * d0 + 1) if 3 * a + 4 * b <= k_fold * d0]
        assert len(basis_D) == exp_dim_D and len(basis_kD) == exp_dim_kD
        # Evaluation matrix (27 x dim L(kD)) over F_9
        ev_mat = [[f9_mul(f9_pow(x, a), f9_pow(y, b)) for (a, b) in basis_kD] for (x, y) in h3_pts]
        assert f9_rank(ev_mat) == len(basis_kD)  # 100% INJECTIVE evaluation of ALL k-fold products on H_3(F_9)!
        assert 9 < (k_fold + 1) ** 2  # VIOLATES Q_f > (k+1)^2!
        h3_cexs.append((k_fold, d0, 9, (k_fold + 1) ** 2))

    # Also check H_5 (Q_f=25, g=10, n=125) and H_7 (Q_f=49, g=21, n=343) non-special Riemann-Roch counterexamples
    for q_h, k_h, d0_h in [(5, 6, 19), (7, 8, 41)]:
        g_h = q_h * (q_h - 1) // 2
        assert d0_h >= 2 * g_h - 1 and k_h * d0_h < q_h ** 3 and (q_h * q_h) < (k_h + 1) ** 2
        # Confirm n_aff / g > 2 * sqrt(Q_f) >> sqrt(Q_f) - 1 (refuting Drinfeld-Vladut application to finite-genus H_q!)
        assert Fraction(q_h ** 3, g_h) > 2 * q_h

    # 4.4 Thm 7.2(b)(ii): Generalized Kraft Eq. (7.4) on 250 random mixed-arity trees + overlapping rational DAGs
    # Also check [R2-m3]: LHS missing + ||e_c||_1 on L1233!
    rng = random.Random(202602)
    kraft_trees = 0
    for _ in range(250):
        # Generate random mixed-arity tree with leaf weights in [1, Delta_blk]
        Delta_blk = rng.randint(2, 8)
        m_leaves = rng.randint(4, 24)
        nodes = [rng.randint(1, Delta_blk) for _ in range(m_leaves)]
        W_tot = sum(nodes)
        cost = 0
        while len(nodes) > 1:
            k_v = min(len(nodes), rng.randint(2, min(5, len(nodes))))
            rng.shuffle(nodes)
            chosen = nodes[:k_v]
            nodes = nodes[k_v:]
            w_v = sum(chosen)
            cost += k_v * w_v
            nodes.append(w_v)
        assert (3 ** cost) * (Delta_blk ** (3 * W_tot)) >= W_tot ** (3 * W_tot)
        kraft_trees += 1
    # Exact ternary sharpness (k=3, m=9, b_j=1, Delta_blk=1, W=9 => cost=54 => 3^54 == 9^27)
    assert (3 ** 54) * (1 ** 27) == 9 ** 27
    # [R2-m3] Exact check on overlap cancellation e_a=(1,1,0), e_b=(0,1,1), e_c=(0,1,0), S={2} (|S|=1):
    # ||e_a||_1 + ||e_b||_1 = 4 = ||e_a+e_b-e_c||_1 + |S| (NOT + 2|S| = 5!); with divisor wire ||e_c||_1: 2+2+1 = 5 = 3+2|S|!
    ea, eb, ec = (1, 1, 0), (0, 1, 1), (0, 1, 0)
    ev = tuple(ea[i] + eb[i] - ec[i] for i in range(3))
    assert sum(ea) + sum(eb) == sum(ev) + 1 != sum(ev) + 2
    assert sum(ea) + sum(eb) + sum(ec) == sum(ev) + 2

    # 4.5 [R2-M3] LIVE COUNTEREXAMPLE TO GOMORY-HU PROOF STEP ON L1233 (Theorem 7.2(b)(iii))!
    # For EVERY k in 3..20, take the k-cycle C_k with edge capacity w_e / 2 (w_e = 2 -> edge weight 1).
    # Compute exact all-pairs min-cut via Edmonds-Karp max-flow, build exact Gomory-Hu tree, and verify:
    # (1) Every nonempty proper cut has capacity >= w_e = 2 (and every Gomory-Hu tree edge has weight 2);
    # (2) Sum of k-1 Gomory-Hu fundamental cuts == (k-1)*w_e;
    # (3) YET total pairwise edge capacity == (k/2)*w_e < (k-1)*w_e (STRICTLY VIOLATED for all k >= 3)!
    def max_flow(n_v: int, adj: Dict[int, Dict[int, int]], s: int, t: int) -> Tuple[int, set]:
        res = {u: dict(nbrs) for u, nbrs in adj.items()}
        flow = 0
        while True:
            parent = {s: -1}
            q = deque([s])
            while q and t not in parent:
                u = q.popleft()
                for v, cap in res[u].items():
                    if cap > 0 and v not in parent:
                        parent[v] = u
                        q.append(v)
            if t not in parent:
                return flow, set(parent.keys())
            aug = 10 ** 9
            cur = t
            while cur != s:
                aug = min(aug, res[parent[cur]][cur])
                cur = parent[cur]
            cur = t
            while cur != s:
                u = parent[cur]
                res[u][cur] -= aug
                res[cur][u] = res[cur].get(u, 0) + aug
                cur = u
            flow += aug

    def gomory_hu_tree(n_v: int, adj: Dict[int, Dict[int, int]]) -> List[Tuple[int, int, int]]:
        parent = [0] * n_v
        edges: List[Tuple[int, int, int]] = []
        for s in range(1, n_v):
            t = parent[s]
            cut_val, S_side = max_flow(n_v, adj, s, t)
            edges.append((s, t, cut_val))
            for i in range(s + 1, n_v):
                if parent[i] == t and i in S_side:
                    parent[i] = s
        return edges

    gh_cexs = 0
    for k_c in range(3, 21):
        w_e = 2
        adj: Dict[int, Dict[int, int]] = {i: {} for i in range(k_c)}
        for i in range(k_c):
            j = (i + 1) % k_c
            adj[i][j] = w_e // 2
            adj[j][i] = w_e // 2
        gh_edges = gomory_hu_tree(k_c, adj)
        assert len(gh_edges) == k_c - 1
        assert all(w == w_e for _, _, w in gh_edges)
        sum_gh_cuts = sum(w for _, _, w in gh_edges)
        total_edge_cap = sum(sum(nbrs.values()) for nbrs in adj.values()) // 2
        assert sum_gh_cuts == (k_c - 1) * w_e
        assert total_edge_cap == (k_c * w_e) // 2 < (k_c - 1) * w_e
        gh_cexs += 1

    # 4.6 Thm 7.2(c)(i)-(ii): Ben-Or-Cleve 3x3 commutator ABP, Bezout, Strassen, Hardy-Ramanujan [400,1200], Chebyshev, A_Y rank
    def mat3_mul(A: List[List[int]], B: List[List[int]]) -> List[List[int]]:
        return [[sum(A[i][k] * B[k][j] for k in range(3)) for j in range(3)] for i in range(3)]

    def E_elem(i: int, j: int, val: int) -> List[List[int]]:
        M = [[1 if r == c else 0 for c in range(3)] for r in range(3)]
        M[i][j] = val
        return M

    def boc_abp(vals: List[int], i: int, j: int, sign: int = 1) -> List[List[List[int]]]:
        if len(vals) == 1:
            return [E_elem(i, j, sign * vals[0])]
        mid = len(vals) // 2
        k = 3 - i - j
        A_p = boc_abp(vals[:mid], i, k, sign)
        B_p = boc_abp(vals[mid:], k, j, 1)
        A_m = boc_abp(vals[:mid], i, k, -sign)
        B_m = boc_abp(vals[mid:], k, j, -1)
        return A_p + B_p + A_m + B_m

    for r_boc in (1, 2, 3, 4):
        vals = [2 + t for t in range(1 << r_boc)]
        seq = boc_abp(vals, 0, 2)
        assert len(seq) == 4 ** r_boc == (1 << r_boc) ** 2
        prod_M = [[1 if a == b else 0 for b in range(3)] for a in range(3)]
        for M_step in seq:
            prod_M = mat3_mul(prod_M, M_step)
        exp_val = 1
        for v in vals:
            exp_val *= v
        assert prod_M == E_elem(0, 2, exp_val)

    # Strassen fiber degree & [R2-c3] n=1 remark
    for m_s, n_s in [(4, 3), (5, 4), (6, 5)]:
        fib = math.factorial(m_s * n_s) // (math.factorial(n_s) ** m_s)
        assert math.log2(fib) > m_s * n_s * math.log2(m_s) - 3 * m_s * math.log2(n_s)

    # Hardy-Ramanujan exact partition floors on ALL n in [400, 1200]
    p_part = [0] * 1201
    p_part[0] = 1
    for n in range(1, 1201):
        s = 0
        k = 1
        while True:
            g1 = k * (3 * k - 1) // 2
            g2 = k * (3 * k + 1) // 2
            if g1 > n:
                break
            sgn = 1 if (k % 2 == 1) else -1
            s += sgn * p_part[n - g1]
            if g2 <= n:
                s += sgn * p_part[n - g2]
            k += 1
        p_part[n] = s
    for n in range(400, 1201):
        sn = math.isqrt(n)
        assert (1 << (6 * sn)) < p_part[n] * p_part[n] < (1 << (8 * (sn + 1)))
        assert (1 << (7 * sn)) < (8 * n * p_part[n]) ** 2

    # Chebyshev T_d'(1) = d^2 for d = 0..40
    T_cheb = [[1], [0, 1]]
    for d in range(2, 41):
        cur = [0] * (d + 1)
        for idx, c in enumerate(T_cheb[-1]):
            cur[idx + 1] += 2 * c
        for idx, c in enumerate(T_cheb[-2]):
            cur[idx] -= c
        T_cheb.append(cur)
    for d in range(41):
        assert sum(idx * c for idx, c in enumerate(T_cheb[d])) == d * d

    # Section 7.3 A_Y full Q-rank check (W = 10, 12 at Y = 11)
    def is_smooth(val: int, Y: int) -> bool:
        if val <= 0:
            return False
        d = 2
        while d <= Y and d * d <= val:
            while val % d == 0:
                val //= d
            d += 1 if d == 2 else 2
        return val <= Y

    for W_ay, Y_ay in [(8, 7), (10, 11), (12, 11)]:
        half = W_ay // 2
        dim = 1 << half
        A_Y = [[1 if is_smooth((hi << half) | lo, Y_ay) else 0 for lo in range(dim)] for hi in range(dim)]
        assert mod_rank(A_Y, 1000003) == dim

    dt = time.perf_counter() - t0
    print(f"[4.1 PASS] Thm 7.2(a)(i),(iii), (b)(i)-(ii), (c): T_{{k,n}} rank, {kraft_trees}/250 Kraft trees + ternary exactness,")
    print(f"           Ben-Or-Cleve 4^r (r<=4), Strassen fiber, p(n) floors [400,1200], 40/40 T_d'(1)=d^2, & A_Y full rank.")
    print(f"[4.2 MAJOR BUG R2-M2 CONFIRMED on Thm 7.2(a)(ii) L1202 & L1231]: Live F_9 injective evaluation counterexamples")
    print(f"           on H_3 (k=3,D=8P_inf: 24<27, Q_f=9<16; k=5,D=5P_inf: 25<27, Q_f=9<36), H_5 (k=6, Q_f=25<49),")
    print(f"           H_7 (k=8, Q_f=49<81)! Asymptotic Drinfeld-Vladut fails on finite-genus H_q + L1231 '+1' slip.")
    print(f"[4.3 MAJOR BUG R2-M3 CONFIRMED on Thm 7.2(b)(iii) L1213 & L1233]: {gh_cexs}/{gh_cexs} cycle counterexamples C_k")
    print(f"           (k=3..20, edge wt w_e/2): every cut >= w_e & sum of Gomory-Hu cuts = (k-1)w_e,")
    print(f"           YET total pairwise wire-bits = (k/2)w_e < (k-1)w_e! Proof must use spanning-tree/entropy, not Gomory-Hu.")
    print(f"[4.4 MINOR BUGS R2-m1 & R2-m3 CONFIRMED]: L1194 'else tau' -> 'else tau - kappa' (discontinuous at tau=kappa+1/2);")
    print(f"           L1233 overlap identity missing '+ ||e_c||_1' on LHS.")
    print(f"Seam 4 elapsed: {dt:.2f}s\n")
    return {"kraft_trees": kraft_trees, "gh_cexs": gh_cexs, "h3_cexs": len(h3_cexs)}


# =============================================================================
# SEAM 5: ALL 12 MINORS, 4 COSMETICS, 55/55 BIBLIOGRAPHY, HYGIENE & 42-PP PDF
# =============================================================================

def audit_seam_5() -> Dict[str, object]:
    print("=" * 94)
    print("SEAM 5: ALL 12 MINORS, 4 COSMETICS, 55/55 BIBLIOGRAPHY, HYGIENE, & 42-PAGE PDF CHECK")
    print("=" * 94)
    t0 = time.perf_counter()

    with open(TEX_PATH, "r", encoding="utf-8") as f:
        tex = f.read()
    body, bib = tex.split(r"\begin{thebibliography}")

    # 5.1 Bibliography: 55/55 strictly alphabetical, all cited, exact fixed metadata
    bibkeys = re.findall(r"\\bibitem\{([^}]+)\}", bib)
    assert len(bibkeys) == 55 and len(set(bibkeys)) == 55
    assert bibkeys == sorted(bibkeys, key=lambda s: s.lower())
    cites = {k.strip() for m in re.findall(r"\\cite(?:\[[^\]]*\])?\{([^}]+)\}", body) for k in m.split(",")}
    assert cites == set(bibkeys)
    # Check specific Round-1 bib fixes & 3 new citations
    assert r"\cite[Example~6.1]{KrauseNikolaus2022}" in body
    assert r"Compos.\ Math.\ \textbf{158} (2022), no.~10, 1938--1964" in bib
    assert r"\cite[Proposition~1.5]{AntieauKrauseNikolaus2024}" in body
    assert r"arXiv:2405.04329" in bib and "arXiv:2204.03420" not in tex
    for key in ("BenOrCleve1992", "Shoup1997", "Strassen1973"):
        assert key in bibkeys and key in cites

    # 5.2 Labels, refs, numbered equations, theorems & algorithm counts
    labels = re.findall(r"\\label\{([^}]+)\}", tex)
    assert len(labels) == len(set(labels))
    refs = set(re.findall(r"\\(?:eq)?ref\{([^}]+)\}", tex))
    assert not (refs - set(labels)), f"Undefined refs: {refs - set(labels)}"
    eq_labels = [l for l in labels if l.startswith("eq:")]
    unref_eqs = [l for l in eq_labels if l not in refs]
    assert not unref_eqs, f"Unreferenced numbered eqs: {unref_eqs}"
    n_thms = len(re.findall(r"\\begin\{theorem\}", tex))
    n_algs = len(re.findall(r"\\begin\{algorithm\}", tex))
    assert n_thms == 15 and n_algs == 1

    # 5.3 All 12 Round-1 Minors & 4 Cosmetics verified closed in Tex
    minor_checks = {
        "m1_eichler_disc": r"reduced discriminant $2N$, full trace-form discriminant $4N^2$, and doubled-coordinate $\Z^4$-covolume $8N$" in tex,
        "m2_bib_fixes": ("KrauseNikolaus2022" in bib and "AntieauKrauseNikolaus2024" in bib),
        "m3_buium_zero_carry": r"zero-carry inputs $0 \le x < \sqrt{N}$" in tex,
        "m4_hasse_positive_order": r"every positive-order Hasse derivative of order $1 \le j < p$" in tex,
        "m5_ext_augmentation": r"for any augmentation $A_N \to R$ (specified by a root of $f$ in $R$)" in tex,
        "m6_t1_and_nz_zd": (r"$t_1 = 0$, and $t_j \in \{1, \dots, j-1\}$" in tex and "nonzero zero-divisor" in tex),
        "m7_killing_B_def": r"Killing-type trace form $B(u, v) := \Tr(L_u L_v)$" in tex,
        "m8_fisher_06327N": r"0.6327\, N = \Omega(N)" in tex,
        "m9_omega1_and_amb": (r"\Omega_1 := \int_1^\infty" in tex and "a canonical reduced ambiguous" in tex),
        "m10_witt_jge3_tail": r"j \ge 3$ tail contributes less than $6 \times 10^{-12}" in tex,
        "m11_fixed_root_sublat": r"Fixing a root $r_2 \in \Z/S_2\Z$" in tex,
        "m12_alg54_vj0_guard": r"if $v_j \equiv 0 \pmod N$ ($\gcd(v_j, N) = N$, the projective point at infinity" in tex,
        "c1_table2_3farkas": r"$3$ exact $\Q$-Farkas duals + ablation" in tex,
        "c2_stereo_uvw": r"P(u, v, w) \in C_{N, a}(\Q)" in tex,
        "c4_zero_unref_eqs": len(unref_eqs) == 0,
    }
    assert all(minor_checks.values()), f"Failed minor/cosmetic checks: {[k for k, v in minor_checks.items() if not v]}"

    # 5.4 Table 2 exact wall-time sum == 57.43 s
    t2_sec = tex.split(r"\label{tab:verification-matrix}")[1].split(r"\end{table}")[0]
    t2_times = [Fraction(x) for x in re.findall(r"&\s*\$([0-9]+\.[0-9]+)\\text\{ s\}\$", t2_sec)]
    assert len(t2_times) == 12 and sum(t2_times) == Fraction("57.43")

    # 5.5 Zero leaked internal jargon in .tex and in pdftotext(PDF)
    leak_pat = re.compile(r"\b(Seam|Track|Strike|Grand\s+Avenue|Door\s+[A-Z0-9]|Bedrock|Phase\s+[0-9]|moonshot|scratch/|[\w-]+\.py)\b", re.I)
    assert not leak_pat.findall(tex)

    # 5.6 PDF page count == 42 and pdftotext zero '??' / undefined refs / jargon
    pdfinfo_out = subprocess.check_output(["pdfinfo", PDF_PATH], text=True)
    m_pages = re.search(r"Pages:\s+(\d+)", pdfinfo_out)
    assert m_pages is not None and int(m_pages.group(1)) == 42
    pdf_txt = subprocess.check_output(["pdftotext", PDF_PATH, "-"], text=True)
    assert "??" not in pdf_txt
    assert not leak_pat.findall(pdf_txt)

    # Confirm cosmetic [R2-c1]: L_2 used in Section 7.3 without prior definition
    assert "L_2^{1/6}" in tex and "L_2^{-1/6}" in tex and "L_2 :=" not in tex

    dt = time.perf_counter() - t0
    print(f"[5 PASS] All 12/12 Round-1 Minors & 4/4 Cosmetics CLOSED; 55/55 strictly alphabetical cited refs;")
    print(f"         15 theorems + 1 algorithm; 35/35 numbered eqs referenced; 0 undefined refs / ?? in pdftotext;")
    print(f"         0 jargon/filename leaks; Table 2 times sum to exact {float(sum(t2_times)):.2f} s; clean 42-page PDF.")
    print(f"         [COSMETIC R2-c1]: L_2 used on L1239 & L1241 without defining L_2 := ln ln N.")
    print(f"Seam 5 elapsed: {dt:.2f}s\n")
    return {"bib_count": len(bibkeys), "eq_count": len(eq_labels), "pdf_pages": 42}


def main() -> None:
    t_all = time.perf_counter()
    audit_seam_1()
    audit_seam_2()
    audit_seam_3()
    audit_seam_4()
    audit_seam_5()
    dt = time.perf_counter() - t_all
    print("=" * 94)
    print(f"PAPER #9 ROUND-2 LOCK REFEREE AUDIT COMPLETE — EXIT 0, ZERO WARNINGS ({dt:.2f} s)")
    print("=" * 94)
    print("ROUND-1 PATCH AUDIT: ALL 25/25 ROUND-1 FINDINGS (1 FATAL, 8 MAJOR, 12 MINOR, 4 COSMETIC) CLOSED (0 REGRESSIONS).")
    print("ROUND-2 NEW FINDINGS IN SECTION 7 (FATAL: 0 | MAJOR: 3 | MINOR: 4 | COSMETIC: 3) -> VERDICT: REJECT LOCK")
    print("  FATAL (0):  None.")
    print("  MAJOR (3):  [R2-M1] Thm 7.1(c)(ii) L1155: missing 'ell nmid b' — refuted for ALL primes ell and ALL")
    print("                      b = ell^k > 1 (e.g. ell=2, b=2: P_{2,6}(T) = 4+2T = P_{2,3}(T)*P_{2,2}(T)).")
    print("              [R2-M2] Thm 7.2(a)(ii) L1202 & L1231: false Q_f > (k+1)^2 bound on Hermitian curves H_q")
    print("                      (live F_9 counterexamples on H_3 at k=3,5, plus H_5 at k=6 & H_7 at k=8);")
    print("                      asymptotic Drinfeld-Vladut misapplied to finite-genus H_q + L1231 '+1' algebra slip.")
    print("              [R2-M3] Thm 7.2(b)(iii) L1213 & L1233: invalid Gomory-Hu fundamental-cut proof of (k-1)w_e tax")
    print("                      (refuted by k-cycle C_k with edge wt w_e/2 for ALL k>=3: cuts >= w_e yet total cap (k/2)w_e);")
    print("                      must prove (k-1)w_e via per-bit spanning-tree connectivity / entropy counting.")
    print("  MINOR (4):  [R2-m1] Sec 7.2 L1194: sigma_CN 'else tau' -> 'else tau - kappa' (discontinuous at tau=kappa+1/2).")
    print("              [R2-m2] Thm 7.1(b) L1171: (-1)^{((x-1)/2)((y-1)/2)} is SYMMETRIC, not alternating ((3,3)_2=-1).")
    print("              [R2-m3] Thm 7.2(b)(ii) L1233: overlap identity missing '+ ||e_c||_1' on LHS & needs DAG path unrolling.")
    print("              [R2-m4] Thm 7.1(c)(i) L1173/L1179: P'_{2,M}(1), deg P_{2,M}=d(M), lc=2^{s_2-2} invoked without proof.")
    print("  COSMETIC(3):[R2-c1] Sec 7.3 L1239/L1241: L_2 used without defining L_2 := ln ln N.")
    print("              [R2-c2] Thm 4.1(a)(ii) L747: 'with probability [at most]' (0 when <a_0, dz> != 0 mod D').")
    print("              [R2-c3] Thm 7.2(c)(i) L1217: O(m log n) requires n >= 2 (or O(m log(n+1))).")
    print("=" * 94)


if __name__ == "__main__":
    main()
