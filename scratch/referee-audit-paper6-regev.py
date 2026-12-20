#!/usr/bin/env python3
r"""
referee-audit-paper6-regev.py
===============================================================================
Independent, Ruthless STOC / Forum of Mathematics, Pi / QIP Referee Audit of
Paper #6 (`paper/unconditional_elementary_regev_quantum_factoring.tex`) and its
Lean 4.37.1 formalization (`lean/RegevQuantum.lean`, `lean/RegevQuantum/*.lean`).

Strict Scope:
  - Read-only inspection of `paper/`, `lean/`, and existing `scratch/` scripts.
  - Zero `lake build` invocations (100% static Lean 4 source audit).
  - Exits 0 when every independent verification and counterexample check passes.

Batteries:
  BATTERY 1 — 5-Line Zero-L-Function 2k-th Moment Proof, Remark 2.2 Bug, and
              Explicit Corollary 2.3 (exact k-th power edge case & constants).
  BATTERY 2 — Section 3.1 Double-Powering-by-M_* Counterexample, Banaszczyk
              Lemma 1.5(ii) Factor-of-2 Audit, Multi-Scale 6-Inequality Sweep
              (all k-jumps), and Exact Proof of the `2.689` / `5.883` Prefactor
              & Downward-Rounding Certification Failures.
  BATTERY 3 — Quantum Circuits (Regime A, B1, B2), `180`/`294` Gate Metrics,
              Invalid `5470x` Pre-Asymptotic Attribution, `delta_mask = 0.0205`
              (and `d+6` DLP adjustment), Odd Prime-Power Lockout Counterexample,
              and Obstruction C Gate-Budget Audit.
  BATTERY 4 — Independent End-to-End 6/6 Oracle-Free 2D HNF DLP Recovery and
              QR-Adversary (`16969 = 71*239`, `551329 = 479*1151`) Verification.
  BATTERY 5 — Static Lean 4.37.1 Audit (5 files, 1,826 lines, 36/36 `#print
              axioms`, zero `sorry`/`admit`/`axiom`/`native_decide`, docstring
              det-sign mismatch, scope gaps) & LaTeX Citation Cross-Check.
"""

from __future__ import annotations

import cmath
import math
import pathlib
import random
import re
import time
from collections import Counter
from fractions import Fraction
from itertools import product
from typing import Dict, List, Tuple

ROOT = pathlib.Path("/Users/user/Documents/personal/gedanken/prime")
TEX_PATH = ROOT / "paper" / "unconditional_elementary_regev_quantum_factoring.tex"
LEAN_ROOT_FILE = ROOT / "lean" / "RegevQuantum.lean"
LEAN_DIR = ROOT / "lean" / "RegevQuantum"


# =============================================================================
# INDEPENDENT ARITHMETIC & EXACT LATTICE / HNF HELPERS
# =============================================================================

def sieve_primes(limit: int) -> List[int]:
    if limit < 2:
        return []
    arr = bytearray(b"\x01") * (limit + 1)
    arr[0] = arr[1] = 0
    for p in range(2, math.isqrt(limit) + 1):
        if arr[p]:
            arr[p * p : limit + 1 : p] = b"\x00" * (((limit - p * p) // p) + 1)
    return [i for i in range(2, limit + 1) if arr[i]]


def factor_int(n: int) -> Dict[int, int]:
    fac: Dict[int, int] = {}
    x, d = n, 2
    while d * d <= x:
        while x % d == 0:
            fac[d] = fac.get(d, 0) + 1
            x //= d
        d += 1 if d == 2 else 2
    if x > 1:
        fac[x] = fac.get(x, 0) + 1
    return fac


def euler_phi(n: int) -> int:
    r = n
    for p in factor_int(n):
        r = (r // p) * (p - 1)
    return r


def mult_order(a: int, N: int) -> int:
    assert math.gcd(a, N) == 1
    ph = euler_phi(N)
    o = ph
    for p, e in factor_int(ph).items():
        for _ in range(e):
            if pow(a, o // p, N) == 1:
                o //= p
            else:
                break
    return o


def zn_star_cyclic(N: int) -> Tuple[List[int], List[int]]:
    fac = factor_int(N)
    gens: List[int] = []
    ords: List[int] = []
    for p, e in fac.items():
        pe = p ** e
        if p == 2:
            if e == 1:
                continue
            elif e == 2:
                loc = [(3, 2)]
            else:
                loc = [(pe - 1, 2), (5, 1 << (e - 2))]
        else:
            ph = (p - 1) * (p ** (e - 1))
            qlist = list(factor_int(ph).keys())
            g = 2
            while True:
                if math.gcd(g, p) == 1 and all(pow(g, ph // q, pe) != 1 for q in qlist):
                    break
                g += 1
            loc = [(g, ph)]
        M_other = N // pe
        inv_other = pow(M_other % pe, -1, pe)
        for lg, lo in loc:
            t = ((lg - 1) * inv_other) % pe
            lifted = (1 + M_other * t) % N
            assert lifted % pe == lg % pe and lifted % M_other == 1 % M_other
            gens.append(lifted)
            ords.append(lo)
    return gens, ords


def bsgs(g: int, h: int, mod: int, order: int) -> int:
    g %= mod
    h %= mod
    m = math.isqrt(order) + 1
    tbl: Dict[int, int] = {}
    cur = 1
    for j in range(m):
        tbl[cur] = j
        cur = (cur * g) % mod
    inv_gm = pow(pow(g, m, mod), -1, mod)
    cur = h
    for i in range(m + 1):
        if cur in tbl:
            x = (i * m + tbl[cur]) % order
            assert pow(g, x, mod) == h
            return x
        cur = (cur * inv_gm) % mod
    raise RuntimeError("BSGS failed")


def dlog_coords(a: int, N: int, gens: List[int], ords: List[int]) -> List[int]:
    fac = factor_int(N)
    out: List[int] = []
    gi = 0
    for p, e in fac.items():
        pe = p ** e
        if p == 2:
            if e == 1:
                continue
            elif e == 2:
                out.append(0 if (a % 4) == 1 else 1)
                gi += 1
            else:
                ap = a % pe
                o1 = 1 << (e - 2)
                if (ap & 3) == 3:
                    c0, targ = 1, (-ap) % pe
                else:
                    c0, targ = 0, ap
                out.extend([c0, bsgs(5, targ, pe, o1)])
                gi += 2
        else:
            out.append(bsgs(gens[gi] % pe, a % pe, pe, ords[gi]))
            gi += 1
    chk = 1
    for g, c in zip(gens, out):
        chk = (chk * pow(g, c, N)) % N
    assert chk == (a % N)
    return out


def exact_relation_lattice(elems: List[int], N: int, gens: List[int], ords: List[int]) -> Tuple[List[List[int]], int]:
    k, r = len(elems), len(ords)
    D = [[0] * k for _ in range(r)]
    for i, a in enumerate(elems):
        dv = dlog_coords(a, N, gens, ords)
        for j in range(r):
            D[j][i] = dv[j]
    cols = k + r
    M = [D[j][:] + [ords[j] if c == j else 0 for c in range(r)] for j in range(r)]
    U = [[1 if i == j else 0 for j in range(cols)] for i in range(cols)]
    rp = 0
    for j in range(r):
        while True:
            nz = [c for c in range(rp, cols) if M[j][c] != 0]
            if not nz:
                break
            piv = min(nz, key=lambda c: abs(M[j][c]))
            if piv != rp:
                for rr in range(r):
                    M[rr][rp], M[rr][piv] = M[rr][piv], M[rr][rp]
                for rr in range(cols):
                    U[rr][rp], U[rr][piv] = U[rr][piv], U[rr][rp]
            if M[j][rp] < 0:
                for rr in range(r):
                    M[rr][rp] = -M[rr][rp]
                for rr in range(cols):
                    U[rr][rp] = -U[rr][rp]
            pv = M[j][rp]
            changed = False
            for c in range(rp + 1, cols):
                if M[j][c] != 0:
                    q = M[j][c] // pv
                    if q != 0:
                        for rr in range(r):
                            M[rr][c] -= q * M[rr][rp]
                        for rr in range(cols):
                            U[rr][c] -= q * U[rr][rp]
                    if M[j][c] != 0:
                        changed = True
            if not changed:
                break
        if M[j][rp] != 0:
            rp += 1
    assert rp == r
    basis = [[U[i][c] for i in range(k)] for c in range(r, cols)]
    det_H = 1
    for j in range(r):
        det_H *= abs(M[j][j])
    ph = 1
    for o in ords:
        ph *= o
    return basis, ph // det_H


def row_hnf(mat: List[List[int]]) -> List[List[int]]:
    M = [row[:] for row in mat]
    nrows, ncols = len(M), len(M[0])
    r = 0
    for col in range(ncols):
        if r >= nrows:
            break
        while True:
            nz = [i for i in range(r, nrows) if M[i][col] != 0]
            if not nz:
                break
            piv = min(nz, key=lambda i: abs(M[i][col]))
            if piv != r:
                M[r], M[piv] = M[piv], M[r]
            if M[r][col] < 0:
                M[r] = [-x for x in M[r]]
            pv = M[r][col]
            changed = False
            for i in range(r + 1, nrows):
                if M[i][col] != 0:
                    q = M[i][col] // pv
                    if q != 0:
                        M[i] = [M[i][c] - q * M[r][c] for c in range(ncols)]
                    if M[i][col] != 0:
                        changed = True
            if not changed:
                break
        if r < nrows and M[r][col] != 0:
            pv = M[r][col]
            for i in range(r):
                q = M[i][col] // pv
                if q != 0:
                    M[i] = [M[i][c] - q * M[r][c] for c in range(ncols)]
            r += 1
    return [row for row in M if any(x != 0 for x in row)]


# =============================================================================
# BATTERY 1: 5-LINE 2k-TH MOMENT PROOF, REMARK 2.2 BUG & COROLLARY 2.3
# =============================================================================

def battery1_moment_and_cor23() -> None:
    print("=" * 100)
    print("BATTERY 1: 5-LINE 2k-TH MOMENT LEMMA, REMARK 2.2 DISCREPANCY & COROLLARY 2.3")
    print("=" * 100)

    # 1.1 Exact brute-force verification across diverse moduli (including k=2, 3)
    for N, k, label in [
        (77, 2, "semiprime 7*11 (Lean witness)"),
        (360, 2, "even 2^3*3^2*5"),
        (343, 2, "odd prime power 7^3"),
        (1009, 3, "prime F_1009^*, k=3"),
    ]:
        X = int((N - 1) ** (1.0 / k))
        while (X + 1) ** k < N:
            X += 1
        while X ** k >= N:
            X -= 1
        assert X ** k < N <= (X + 1) ** k
        P = [p for p in sieve_primes(X) if N % p != 0]
        gens, ords = zn_star_cyclic(N)
        ph = euler_phi(N)
        dls = [dlog_coords(p, N, gens, ords) for p in P]
        lhs = 0.0
        for a in product(*(range(o) for o in ords)):
            s = sum(cmath.exp(2j * math.pi * sum(aj * dj / oj for aj, dj, oj in zip(a, dl, ords))) for dl in dls)
            lhs += (abs(s) / len(P)) ** (2 * k)
        ctr = Counter()
        for tup in product(P, repeat=k):
            pr = 1
            for p in tup:
                pr *= p
            ctr[pr] += 1
        exact_int = ph * sum(v * v for v in ctr.values()) / (len(P) ** (2 * k))
        ub = ph * math.factorial(k) / (len(P) ** k)
        assert abs(lhs - exact_int) < 1e-9 * max(1.0, exact_int)
        assert exact_int <= ub + 1e-12
        print(f"  [1.1] N={N:>4d} ({label:<30s}) k={k} X={X:>2d} |P|={len(P):>2d}: "
              f"LHS={lhs:>8.4f} == IntComb={exact_int:>8.4f} <= UB={ub:>8.4f} [PASS]")

    # 1.2 Expose Remark 2.2 (line 263) numerical hallucination at N=143, k=2, X=37!
    N_r, k_r, X_r = 143, 2, 37
    P_r = [p for p in sieve_primes(X_r) if N_r % p != 0]
    assert len(P_r) == 10, f"Expected |P_143(37)|=10, got {len(P_r)}"
    ctr_mod = Counter((p * q) % N_r for p, q in product(P_r, repeat=2))
    lhs_r = euler_phi(N_r) * sum(v * v for v in ctr_mod.values()) / (len(P_r) ** 4)
    ub_r = euler_phi(N_r) * math.factorial(k_r) / (len(P_r) ** k_r)
    assert abs(lhs_r - 2.616) < 1e-9 and abs(ub_r - 2.400) < 1e-9 and lhs_r > ub_r
    print(f"  [1.2] FINDING (MINOR, tex:263 Remark 2.2): At N=143, k=2, X=37:")
    print(f"        Paper claims |P|=9, LHS=4.531 > UB=2.963.")
    print(f"        EXACT values: |P|={len(P_r)} ({P_r}), LHS={lhs_r:.3f} > UB={ub_r:.3f} (still violates (2.1), all 3 numbers wrong!).")

    # 1.3 Corollary 2.3 strictness edge case & constants check
    # Edge case: N = m^k => floor((N-1)^{1/k}) == m - 1 == N^{1/k} - 1 (NOT strictly >)
    m_edge, k_edge = 100, 2
    N_edge = m_edge ** k_edge
    X_edge = math.isqrt(N_edge - 1)
    assert X_edge == m_edge - 1  # equality holds!
    pref = math.exp(0.01) * math.sqrt(2.0 * math.pi) * math.exp(1.0 / 24.0)
    base = 1.0 / (math.e * 0.99)
    assert abs(pref - 2.639541) < 1e-5 and pref < 3.0
    assert abs(base - 0.371595) < 1e-5 and base < 0.38
    print(f"  [1.3] Corollary 2.3 constants verified: pref={pref:.6f} < 3 (note tex:295 writes 2.640..., actual 2.6395...), "
          f"base={base:.6f} < 0.38;")
    print(f"        Minor tex:285 slip: floor((N-1)^(1/k)) = N^(1/k)-1 (not strictly >) when N=m^k (e.g. N={N_edge}, k={k_edge}: X={X_edge}).")


# =============================================================================
# BATTERY 2: SEC 3.1 DOUBLE-POWERING BUG, BANASZCZYK, & 2.689/5.883 FAILURES
# =============================================================================

def battery2_gaussian_and_explicit_constants() -> None:
    print("\n" + "=" * 100)
    print("BATTERY 2: SEC 3.1 DOUBLE-POWERING BUG, BANASZCZYK 2x FACTOR, & 2.689 / 5.883 AUDIT")
    print("=" * 100)

    # 2.1 COUNTEREXAMPLE TO SECTION 3.1 (eqs. 3.1, 3.3, line 326): double-powering by M_*!
    # Take N=5, G=(Z/5Z)^* ~ Z/4Z, M_*=2, d=1, r=0, b_1=2 => c_1 = b_1^{M_*} = 4, L_{M_*} = 2Z, det = 2.
    s_ex = 3.0
    rho_L_true = sum(math.exp(-math.pi * ((2 * z) ** 2) / (s_ex ** 2)) for z in range(-40, 41))
    rho_Z = sum(math.exp(-math.pi * (z ** 2) / (s_ex ** 2)) for z in range(-40, 41))
    # Characters in G_hat^{M_*} = {psi^2 : psi mod 5} = {chi_0, Legendre(-/5)}.
    # Evaluated at c_1 = 4 (PAPER'S BUGGY EQ 3.1): chi_0(4)=1, leg(4/5)=+1 => phases theta=0, 0!
    def G_1d(s: float, theta: float) -> float:
        return s * sum(math.exp(-math.pi * (s * (k - theta)) ** 2) for k in range(-10, 11))

    paper_rhs_buggy = 0.5 * (G_1d(s_ex, 0.0) + G_1d(s_ex, 0.0))
    fixed_rhs = 0.5 * (G_1d(s_ex, 0.0) + G_1d(s_ex, 0.5))
    assert abs(paper_rhs_buggy - rho_Z) < 1e-12
    assert abs(paper_rhs_buggy - rho_L_true) > 1.0  # OFF BY FACTOR ~2!
    assert abs(fixed_rhs - rho_L_true) < 1e-12
    print("  [2.1] FINDING (MAJOR/FATAL PROOF BUG, tex:326-362): Double-powering by M_* in Sec 3.1!")
    print(f"        Counterexample N=5, M_*=2, b_1=2 (c_1=4, L_M=2Z, det=2), s={s_ex}:")
    print(f"        True rho_s(L_M)={rho_L_true:.8f} | Buggy Eq.(3.1) G_{{chi,s}}(c_1)={paper_rhs_buggy:.8f} (= rho_s(Z)!) | Fixed G_{{chi,s}}(b_1)={fixed_rhs:.8f}")
    print("        Also |H_bar| = |G_hat^{M_*} / H^perp(c)| = 1 != 2 = |H| = det(L_M) under the paper's definition!")

    # 2.2 Banaszczyk Lemma 1.5(ii) shifted-coset factor of 2 check (tex:424)
    c_ban = math.sqrt(2.0 * math.pi * math.e) * math.exp(-math.pi)
    assert abs(c_ban - 0.1785915) < 1e-6
    val_k1_with_2 = 2.0 * c_ban * 1.5
    val_k2_with_2 = 2.0 * (c_ban ** 2) * 1.5
    assert val_k1_with_2 > 0.5 and val_k2_with_2 < 0.5
    print(f"  [2.2] FINDING (MINOR/MOD, tex:424): Banaszczyk Lemma 1.5(ii) for shifted cosets L-u has factor 2:")
    print(f"        At k_dim=1: 2*(sqrt(2*pi*e)*e^-pi)^1 * 3/2 = {val_k1_with_2:.4f} > 0.5 (FAILS!).")
    print(f"        At k_dim>=2 (d+r>=2): 2*(sqrt(2*pi*e)*e^-pi)^2 * 3/2 = {val_k2_with_2:.4f} < 0.5 (RECOVERED if k_dim>=2 is noted!).")

    # 2.3 EXACT AUDIT OF THE `e^{2.689 d}` & `e^{5.883 L}` & `e^{2.689 L}` EXPONENT CLAIMS!
    alpha0, beta, cv, C0, CX, gam, r = 0.72, 0.92, 1.12, 1.30, 12.0, 3.0, 2
    asym_L1 = 1.0 / alpha0 + C0
    asym_L2 = 1.0 / 0.30 + 2.55
    assert abs(asym_L1 - 968.0 / 360.0) < 1e-12
    assert asym_L2 > 5.883  # 5.883333... > 5.883!

    print("  [2.3] FINDING (MAJOR/FATAL EXPLICIT BOUND BUG, tex:96,204,207,446,454,464-469):")
    print(f"        Exact 1/alpha0 + C0: L^1 = 968/360 = {asym_L1:.6f} (headroom to 2.689 = {2.689-asym_L1:.6f});")
    print(f"                             L^2 = 1/0.30 + 2.55 = {asym_L2:.6f} > 5.883 (ROUNDED DOWN — FALSE FOR ALL N!).")
    # Compute exact effective exponent including 2*sqrt(d+r)*sqrt(ln(Omega_0^2*(d+r)^2)) for Fixed-d L^1:
    first_pass_2689_d = None
    first_pass_2689_L = None
    for exp_n in [16, 20, 24, 28, 30, 34, 35, 40]:
        log2N = 2 ** exp_n
        lnN = log2N * math.log(2.0)
        d = math.ceil(math.sqrt(lnN))
        L_sc = lnN / d
        ln_Om_d = C0 * d
        ln_Om_L = C0 * L_sc
        eff_d = ((1.0 / alpha0) * L_sc + ln_Om_d + math.log(2.0 * math.sqrt(d + r))
                 + 0.5 * math.log(2.0 * (ln_Om_d + math.log(d + r)))) / d
        eff_L = ((1.0 / alpha0) * L_sc + ln_Om_L + math.log(2.0 * math.sqrt(d + r))
                 + 0.5 * math.log(2.0 * (ln_Om_L + math.log(d + r)))) / d
        # Also check worst-case M_* <= exp(d / alpha0) as written in Lemma 2.4(1) parenthetical:
        eff_d_upper = (asym_L1 * d + math.log(2.0 * math.sqrt(d + r))
                       + 0.5 * math.log(2.0 * (ln_Om_d + math.log(d + r)))) / d
        if eff_d_upper <= 2.689 and first_pass_2689_d is None:
            first_pass_2689_d = exp_n
        if eff_L <= 2.689 and first_pass_2689_L is None:
            first_pass_2689_L = exp_n
        if exp_n in (16, 20, 30, 34, 35, 40):
            print(f"        Fixed-d L^1 log2N=2^{exp_n:2d} (d={d:7d}): eff_exp(Om=e^{{C0*d}},M<=e^{{d/a0}})={eff_d_upper:.6f}, "
                  f"eff_exp(Om=e^{{C0*L}})={eff_L:.6f}  {'FAIL (>2.689!)' if eff_L > 2.689 else 'ok'}")
    # Assert failure at 2^16, 2^20, 2^24, 2^28, 2^30 (and up to 2^34 for worst-case L_scale=d)!
    assert first_pass_2689_d == 35 and first_pass_2689_L == 34

    # Check Rebalanced L^1 & L^2 effective exponent over L_scale at 2^20..2^40:
    for tag, a0r, C0r, claimed in [("Rebal L^2", 0.30, 2.55, 5.883), ("Rebal L^1", 0.72, 1.30, 2.689)]:
        lnN20 = (2 ** 20) * math.log(2.0)
        d20 = math.ceil(math.sqrt(lnN20 / math.log(lnN20)))
        L20 = lnN20 / d20
        eff20 = (1.0 / a0r + C0r) + (math.log(2.0 * math.sqrt(d20 + r))
                                     + 0.5 * math.log(2.0 * (C0r * L20 + math.log(d20 + r)))) / L20
        assert eff20 > claimed
        print(f"        {tag} at log2N=2^20 (d={d20}, L_sc={L20:.1f}): actual eff_C_basis={eff20:.6f} > claimed {claimed} [FAIL!]")

    # 2.4 Independent full sweep of ALL 6 inequalities for Fixed-d L^1 (every integer log2N in [65536, 500000]!)
    #     AND check Table 2 Panel A discrepancy between Omega_0 = e^{C_0 d} (door2) vs e^{C_0 L_scale} (paper line 406)
    kjump_fails = 0
    for log2N in range(65536, 500001):
        lnN = log2N * math.log(2.0)
        d = math.ceil(math.sqrt(lnN))
        L_sc = lnN / d
        k = math.ceil(lnN / (CX * d * math.log(d)))
        lnX = lnN / k
        delta_om = log2N * lnX * math.exp(-min(lnX, 700.0))
        ok1 = (k >= 2) and (lnX >= 20.0) and (math.log(k) - lnX <= math.log(0.005)) and (delta_om <= 0.01)
        ln_base = math.log(3.0 * math.sqrt(k)) + k * math.log(0.38 * lnN)
        ln_Om = C0 * L_sc  # paper's literal definition (line 406)
        s_over_Om = math.sqrt(2.0 * (ln_Om + math.log(d + r)))
        ok_s10 = s_over_Om >= 10.0  # Lemma 3.2 hypothesis!
        ok_d22 = d >= 22            # line 410 +1/d fencepost hypothesis!
        ln_t38 = math.log(3.0) + (2.0 - 2.0 * math.pi) * ln_Om - 2.0 * math.pi * math.log(d + r)
        ok2 = (d + r) * math.exp(max(ln_t38, -700.0)) < 1e-3
        ln_Ev1 = ln_base + 2.0 * k * gam * math.log(d)
        ok3 = (math.log(4.8) + ln_Ev1 - ln_Om + gam * math.log(d)) < 0.0
        t_min = gam * math.log(d) - math.log(1.3)
        t_max = lnN / (beta * d)
        gap312 = min((cv - 1.0) * t_min - math.log(2.2), ln_Om - cv * t_max - math.log(20.0))
        ok4 = gap312 > 0.0
        w313 = max(
            (2.0 * (ln_base + 2.0 * k * cv * tt) + cv * tt + cv * alpha0 * tt * d
             + (1.0 + alpha0 * d) * math.exp(-cv * tt) - beta * tt * d) / (tt * d)
            for tt in (t_min, t_max)
        )
        ok5 = w313 < 0.0
        m0 = math.ceil(t_min * d)
        # Include exact Markov 10.01 factor from line 422!
        ln_fail_prob = math.log(10.01) - math.log(1.0 - math.exp(-(1.0 - beta))) - (1.0 - beta) * m0
        ok6 = ln_fail_prob < -260.0
        if not (ok1 and ok_s10 and ok_d22 and ok2 and ok3 and ok4 and ok5 and ok6):
            kjump_fails += 1
    assert kjump_fails == 0
    # Check exact Table 2 Panel A L3.11 discrepancy at 2^16
    lnN16 = 65536 * math.log(2.0)
    d16 = math.ceil(math.sqrt(lnN16))
    k16 = math.ceil(lnN16 / (CX * d16 * math.log(d16)))
    ln_base16 = math.log(3.0 * math.sqrt(k16)) + k16 * math.log(0.38 * lnN16)
    L311_d16 = math.log(4.8) + ln_base16 + (2 * k16 + 1) * gam * math.log(d16) - C0 * d16
    L311_L16 = math.log(4.8) + ln_base16 + (2 * k16 + 1) * gam * math.log(d16) - C0 * (lnN16 / d16)
    ln_fail_16 = math.log(10.01) - math.log(1.0 - math.exp(-(1.0 - beta))) - (1.0 - beta) * math.ceil((gam * math.log(d16) - math.log(1.3)) * d16)
    print(f"  [2.4] All 6 explicit inequalities + s>=10*Om + d>=22 + P_fail<e^-260 PASS for EVERY log2N in [65536, 500000] (0 k-jump fails!).")
    print(f"        Exact P_fail exponent at log2N=65536: {ln_fail_16:.2f} < -260 (PASS);")
    print(f"        Minor Table 2 Panel A drift: L3.11={L311_d16:.1f} (door2 Om=e^{{C0*d}}) vs {L311_L16:.1f} (paper Om=e^{{C0*L_sc}}).")


# =============================================================================
# BATTERY 3: QUANTUM CIRCUITS (REGIMES A, B1, B2), PRIME POWERS & OBSTRUCTION C
# =============================================================================

def battery3_circuits_and_barriers() -> None:
    print("\n" + "=" * 100)
    print("BATTERY 3: QUANTUM CIRCUITS (REGIMES A/B1/B2), 180/294, delta_mask, PRIME POWERS & OBSTRUCTION C")
    print("=" * 100)

    # 3.1 Verify Regime A normalized gate constants (~180 in L^1, ~294 in L^2) & expose 5470x misattribution!
    metrics = {}
    for label, a0, C0, ck in [("L1", 0.72, 1.30, 0.015), ("L2", 0.30, 2.55, 0.02)]:
        n40 = 2 ** 40
        lnN = n40 * math.log(2.0)
        d = math.ceil(math.sqrt(lnN / math.log(lnN)))
        k = math.floor(ck * d)
        m_bits = math.ceil(n40 / k)
        lg_n = math.log2(n40)
        k1 = max(1, math.floor(n40 / (m_bits * lg_n)))
        B = math.ceil(d / k1)
        ell_bits = ((1.0 / a0 + C0) * (lnN / d)) / math.log(2.0)
        # Note: door2 line 709 omits Q_tree in G_est; line 983 adds Q_tree!
        G_no_tree = ell_bits * B * (n40 * lg_n)
        Q_tree = (k1 * m_bits) * math.log2(k1) * math.log2(k1 * m_bits)
        G_with_tree = ell_bits * B * (n40 * lg_n + Q_tree)
        norm_no = G_no_tree / ((n40 ** 1.5) * (lg_n ** 2.5))
        norm_with = G_with_tree / ((n40 ** 1.5) * (lg_n ** 2.5))
        metrics[label] = (norm_no, norm_with)
    assert abs(metrics["L1"][0] - 179.76) < 0.1 and abs(metrics["L2"][0] - 293.82) < 0.1
    print(f"  [3.1] Regime A normalized gate metric at log2N=2^40:")
    print(f"        L^1: {metrics['L1'][0]:.2f} (matches paper ~180 without Q_tree; with Q_tree = {metrics['L1'][1]:.2f})")
    print(f"        L^2: {metrics['L2'][0]:.2f} (matches paper ~294 without Q_tree; with Q_tree = {metrics['L2'][1]:.2f})")

    # Check G_Pil / G_regA across n = 2^16, 2^20..2^40 & k1>=2 crossover
    ratios_valid = []
    ratio_2_16 = None
    k1_first_ge2_L1 = None
    for exp_n in range(16, 41):
        n = 2 ** exp_n
        lnN = n * math.log(2.0)
        lg_n = math.log2(n)
        d_std = math.ceil(math.sqrt(lnN))
        m_pil = (1000.0 * d_std * math.log(d_std)) / math.log(2.0)
        ell_pil = (42.0 * d_std) / math.log(2.0)
        L_pil = d_std * m_pil
        G_pil = ell_pil * (n * lg_n + L_pil * math.log2(d_std) * math.log2(L_pil))

        d_reb = math.ceil(math.sqrt(lnN / math.log(lnN)))
        k_reb_raw = math.floor(0.015 * d_reb)
        k_reb = max(1, k_reb_raw)
        m_reb = math.ceil(n / k_reb)
        ell_reb = (2.689 * (lnN / d_reb)) / math.log(2.0)
        k1 = max(1, math.floor(n / (m_reb * lg_n)))
        if k1 >= 2 and k1_first_ge2_L1 is None:
            k1_first_ge2_L1 = exp_n
        B = math.ceil(d_reb / k1)
        Q_tr = 0.0 if k1 <= 1 else (k1 * m_reb) * math.log2(k1) * math.log2(k1 * m_reb)
        G_regA = ell_reb * B * (n * lg_n + Q_tr)
        rat = G_pil / G_regA
        if exp_n == 16:
            assert k_reb_raw == 0  # INVALID k=0 clamped to 1!
            ratio_2_16 = rat
        if exp_n in (20, 24, 28, 32, 40):
            ratios_valid.append((exp_n, rat))
    assert ratio_2_16 is not None and ratio_2_16 > 5400.0
    assert max(r for _, r in ratios_valid) < 2000.0 and k1_first_ge2_L1 == 29
    print(f"  [3.2] FINDING (MODERATE, tex:518,528): Concrete gate speedup & k_1 crossover:")
    print(f"        Paper claims '>200x to >5400x' across 2^20..2^40; ACTUAL range on [2^20,2^40] is "
          f"{min(r for _,r in ratios_valid):.1f}x..{max(r for _,r in ratios_valid):.1f}x!")
    print(f"        The {ratio_2_16:.1f}x came from INVALID n=2^16 where floor(0.015*d)=0 (clamped to k=1 < 2!).")
    print(f"        Also L^1 k_1>=2 starts at n=2^{k1_first_ge2_L1} (paper line 518 says 2^30).")

    # 3.3 Regime B2 delta_mask exact audit (including d+4 vs d+6 DLP calls)
    n_m = 2048
    d_m = math.ceil(math.sqrt(n_m * math.log(2.0)))
    assert d_m == 38
    dm_comp = (d_m + 4) * math.sqrt(1.0 - (2 * 4 * 6) / (3 * 5 * 7))
    dm_strip_d4 = (d_m + 4) / n_m
    dm_strip_d6 = (d_m + 6) / n_m
    assert abs(dm_comp - 30.9451) < 1e-3 and abs(dm_strip_d4 - 0.020508) < 1e-5
    print(f"  [3.3] Regime B2 delta_mask at n=2048 (d={d_m}):")
    print(f"        Unstripped 3*5*7*q: {dm_comp:.2f} (matches paper 30.95);")
    print(f"        After p<=n^3 stripping: (d+4)/n={dm_strip_d4:.4f} (matches 0.0205); DLP needs (d+r+4)/n={dm_strip_d6:.4f} << 1/4.")

    # 3.4 COUNTEREXAMPLE TO THEOREM 1.1 LINE 172 ("non-squarefree prime powers")!
    # Every odd prime power N = p^e (e >= 2) has cyclic (Z/N Z)^* => ONLY 2 square roots of 1 (+1, -1) => 0 splits!
    for p, e in [(7, 3), (13, 2), (17, 2)]:
        N_pp = p ** e
        sqroots = [x for x in range(1, N_pp) if math.gcd(x, N_pp) == 1 and (x * x) % N_pp == 1]
        assert sqroots == [1, N_pp - 1], f"Unexpected non-trivial sqrt mod {N_pp}: {sqroots}"
    print("  [3.4] FINDING (MAJOR, tex:172): Odd prime powers N=p^e (7^3, 13^2, 17^2) have ONLY {+1,-1} as sqrt(1)!")
    print("        Order-finding / square-root splitting FAILS 100% on prime powers; classical perfect-power check is mandatory!")

    # 3.5 Verify Regime B1 RV+KMY qubit estimate using RV Main Theorem 1.1 formula
    # RV Main Theorem 1.1: S + ((C + 2) / log2(phi) + 6) * n. With our unconditional C = 2.689 and KMY S ~ 3n..5n:
    phi_g = (1.0 + math.sqrt(5.0)) / 2.0
    rv_const_uncond = (2.689 + 2.0) / math.log2(phi_g) + 6.0
    print(f"  [3.5] Regime B1 RV Main Thm 1.1 constant with C=2.689: ({2.689+2:.3f}/log2(phi) + 6)*n = {rv_const_uncond:.2f}n + S_KMY (~16-20n).")
    print("        FINDING (MAJOR, tex:533): Parenthetical 'or O(d)=o(n) under semiclassical QFT [3]' is FALSE for RV Algorithm 5.2!")

    # 3.6 Obstruction C gate budget arithmetic check (tex:224, 569)
    # With ell = sqrt(n), shared K-prime tree cost per call is ell * (K log Y) * log^2 n.
    # Beating Shor (n^2 log n) requires K log Y <= n^{3/2} / log n; beating Regev (n^{3/2} log n) requires K log Y <= n / log n!
    n_c = 10 ** 8
    lg = math.log2(n_c)
    k_regev = n_c / (lg ** 2)
    k_shor = (n_c ** 1.5) / (lg ** 2)
    assert k_shor > 1000.0 * k_regev
    print(f"  [3.6] FINDING (MAJOR, tex:224,569): Obstruction C confuses Shor's gate budget with Regev's:")
    print(f"        At n=10^8, K*log Y <= n/log n gives K<={k_regev:.0f} (Regev O(n^1.5 log n) budget),")
    print(f"        whereas Shor O(n^2 log n) allows K*log Y <= n^1.5/log n (K<={k_shor:.0f} >> n)!")


# =============================================================================
# BATTERY 4: INDEPENDENT 6/6 ORACLE-FREE 2D HNF DLP & QR-ADVERSARY CHECKS
# =============================================================================

def battery4_dlp_hnf_and_qr() -> None:
    print("\n" + "=" * 100)
    print("BATTERY 4: INDEPENDENT 6/6 ORACLE-FREE 2D HNF DLP RECOVERY & QR-ADVERSARY VERIFICATION")
    print("=" * 100)

    # 4.1 Independent 6/6 Oracle-Free 2D HNF DLP on the EXACT 6 Table 4 Panel B instances!
    rng = random.Random(20261220)
    small_p = sieve_primes(200)
    dlp_cases = [
        (1019, "safe prime F_1019^*"),
        (10007, "prime F_10007^*"),
        (65537, "Fermat prime F_65537^*"),
        (104729, "17-bit prime F_104729^*"),
        (1000003, "20-bit prime F_1000003^*"),
        (10807, "composite (Z/10807Z)^*"),
    ]
    for N, desc in dlp_cases:
        gens, ords = zn_star_cyclic(N)
        d = 4
        b_list = [p for p in small_p if N % p != 0][:d]
        g = rng.randrange(2, N - 1)
        while math.gcd(g, N) != 1:
            g = rng.randrange(2, N - 1)
        r_true = mult_order(g, N)
        x_true = rng.randrange(1, r_true)
        y = pow(g, x_true, N)

        L_basis, _ = exact_relation_lattice(b_list + [g, y], N, gens, ords)
        # Oracle-free extraction: HNF on full lattice, isolate rows with first d coords = 0,
        # swap to [f_2, f_1] and run 2D row-HNF => [[1, c], [0, ord(g)]]!
        H_full = row_hnf(L_basis)
        sub2 = [row[-2:] for row in H_full if all(v == 0 for v in row[:d])]
        H2 = row_hnf([[f2, f1] for f1, f2 in sub2])
        assert len(H2) == 2 and H2[0][0] == 1 and H2[1][0] == 0 and H2[1][1] > 0
        ord_rec = H2[1][1]
        x_rec = (-H2[0][1]) % ord_rec
        assert ord_rec == r_true and x_rec == x_true and pow(g, x_rec, N) == y
        print(f"  [4.1] N={N:>7d} ({desc:<24s}): H2={H2} => ord={ord_rec}=={r_true}, x={x_rec}=={x_true} [EXACT 6/6]")

    # 4.2 Independent QR-adversary verification for Lean's N=16969=71*239 & Paper's N=551329=479*1151
    for p, q, primes_b, x_adjoin, exp_fac in [
        (71, 239, [2, 3, 5], 11, 239),
        (479, 1151, [2, 3, 5, 7, 11], None, None),
    ]:
        N = p * q
        assert p % 4 == 3 and q % 4 == 3
        for b in primes_b:
            assert pow(b, (p - 1) // 2, p) == 1 and pow(b, (q - 1) // 2, q) == 1
        if x_adjoin is not None:
            r_x = mult_order(x_adjoin, N)
            assert r_x % 2 == 0 and 1190 % r_x == 0
            assert pow(x_adjoin, 1190, N) == 1
            assert math.gcd(pow(x_adjoin, 595, N) - 1, N) == exp_fac
        print(f"  [4.2] QR-Adversary N={p}*{q}={N}: primes {primes_b} all QR mod p,q (100% lockout)"
              + (f"; adjoin x={x_adjoin} => gcd={exp_fac} [OK]" if x_adjoin else " [OK]"))


# =============================================================================
# BATTERY 5: STATIC LEAN 4.37.1 AUDIT (ZERO lake build) & LATEX CROSS-CHECK
# =============================================================================

def strip_lean_comments(src: str) -> str:
    # Remove block comments /- ... -/ (handling non-nested and single-level) and line comments -- ...
    out = []
    i, n, depth = 0, len(src), 0
    while i < n:
        if depth == 0 and src[i : i + 2] == "--":
            while i < n and src[i] != "\n":
                i += 1
        elif src[i : i + 2] == "/-":
            depth += 1
            i += 2
        elif depth > 0 and src[i : i + 2] == "-/":
            depth -= 1
            i += 2
        elif depth == 0:
            out.append(src[i])
            i += 1
        else:
            i += 1
    return "".join(out)


def battery5_static_lean_and_tex_audit() -> None:
    print("\n" + "=" * 100)
    print("BATTERY 5: STATIC LEAN 4.37.1 AUDIT (ZERO lake build) & LATEX CITATION CROSS-CHECK")
    print("=" * 100)

    lean_files = [
        LEAN_ROOT_FILE,
        LEAN_DIR / "ElementaryMomentBound.lean",
        LEAN_DIR / "GaussianLatticeBounds.lean",
        LEAN_DIR / "RebalancedCircuitTradeoffs.lean",
        LEAN_DIR / "WitnessAndAxioms.lean",
    ]
    expected_lines = {
        "RegevQuantum.lean": 6,
        "ElementaryMomentBound.lean": 553,
        "GaussianLatticeBounds.lean": 608,
        "RebalancedCircuitTradeoffs.lean": 316,
        "WitnessAndAxioms.lean": 343,
    }
    total_lines = 0
    forbidden_hits: List[str] = []
    defined_theorems: Dict[str, str] = {}
    print_axioms: List[str] = []

    forbidden_pat = re.compile(r"\b(sorry|admit|axiom|native_decide|unsafe|partial|implemented_by)\b")
    thm_pat = re.compile(r"^\s*(?:private\s+)?theorem\s+([A-Za-z0-9_']+)", re.M)
    ax_pat = re.compile(r"^\s*#print\s+axioms\s+RegevQuantum\.([A-Za-z0-9_']+)", re.M)

    for fp in lean_files:
        raw = fp.read_text(encoding="utf-8")
        nlines = len(raw.splitlines())
        assert nlines == expected_lines[fp.name], f"Line count mismatch in {fp.name}: {nlines} != {expected_lines[fp.name]}"
        total_lines += nlines
        code = strip_lean_comments(raw)
        for m in forbidden_pat.finditer(code):
            # Ignore `#print axioms` (plural `axioms`, not `axiom`)
            forbidden_hits.append(f"{fp.name}: {m.group(0)}")
        for m in thm_pat.finditer(code):
            defined_theorems[m.group(1)] = fp.name
        for m in ax_pat.finditer(code):
            print_axioms.append(m.group(1))

    assert total_lines == 1826, f"Expected 1826 total Lean lines, got {total_lines}"
    assert len(forbidden_hits) == 0, f"Forbidden tokens found in Lean code: {forbidden_hits}"
    assert len(print_axioms) == 36, f"Expected 36 #print axioms, got {len(print_axioms)}"
    assert len(set(print_axioms)) == 36, "Duplicate #print axioms entries!"
    for name in print_axioms:
        assert name in defined_theorems, f"Audited theorem {name} not defined!"

    # Check WitnessAndAxioms.lean docstring det(-60) vs code det(+60) mismatch!
    wa_raw = (LEAN_DIR / "WitnessAndAxioms.lean").read_text(encoding="utf-8")
    assert "[[2,3,1],[4,-1,1],[0,-2,4]]" in wa_raw and "!![4, -1, 1; 2, 3, 1; 0, -2, 4]" in wa_raw
    # Check 3x3 determinants explicitly
    det_doc = 2 * (-1 * 4 - 1 * (-2)) - 3 * (4 * 4 - 1 * 0) + 1 * (4 * (-2) - (-1) * 0)
    det_code = 4 * (3 * 4 - 1 * (-2)) - (-1) * (2 * 4 - 1 * 0) + 1 * (2 * (-2) - 3 * 0)
    assert det_doc == -60 and det_code == 60

    print(f"  [5.1] Static Lean 4 check: 5 files, {total_lines} lines exact; 36/36 unique `#print axioms` defined;")
    print("        0 sorry, 0 admit, 0 custom axiom, 0 native_decide, 0 unsafe/partial/implemented_by [PASS].")
    print(f"  [5.2] Minor Lean docstring bug (WitnessAndAxioms.lean:13): header lists [[2,3,1],[4,-1,1],[0,-2,4]] (det={det_doc})")
    print(f"        whereas theorem witness_lattice_77 (line 129) uses !![4,-1,1; 2,3,1; 0,-2,4] (det={det_code}).")

    # Cross-check Table 3 in Paper #6 against the exact 36 `#print axioms` theorems!
    tex = TEX_PATH.read_text(encoding="utf-8")
    tab3_match = re.search(r"\\label\{tab:lean\}(.*?)\\end\{table\}", tex, re.S)
    assert tab3_match is not None
    tab3_clean = re.sub(r"\\allowbreak\s*", "", tab3_match.group(1)).replace("\\_", "_")
    missing_from_tab3 = [t for t in print_axioms if t not in tab3_clean]
    assert len(missing_from_tab3) == 0, f"Theorems missing from Table 3: {missing_from_tab3}"
    print("  [5.3] Table 3 <-> WitnessAndAxioms.lean 1-to-1 match: all 36/36 audited theorem names appear verbatim [PASS].")

    # Check LaTeX bibliography: 17 bibitems, detect uncited entries!
    bibkeys = re.findall(r"\\bibitem\{([^}]+)\}", tex)
    assert len(bibkeys) == 17
    uncited = [
        k for k in bibkeys
        if not re.search(r"\\cite(?:\[[^\]]*\])?\{[^}]*\b" + re.escape(k) + r"\b[^}]*\}", tex)
    ]
    assert set(uncited) == {"LenstraLenstraLovasz1982", "MicciancioRegev2007"}
    print(f"  [5.4] LaTeX bibliography: {len(bibkeys)} entries; FINDING (MINOR): 2 UNCITED bibitems: {uncited}.")


def main() -> None:
    t0 = time.time()
    battery1_moment_and_cor23()
    battery2_gaussian_and_explicit_constants()
    battery3_circuits_and_barriers()
    battery4_dlp_hnf_and_qr()
    battery5_static_lean_and_tex_audit()
    print("\n" + "=" * 100)
    print(f"PAPER #6 REFEREE AUDIT SCRIPT COMPLETE in {time.time() - t0:.2f}s — ALL ASSERTIONS PASSED (EXIT 0).")
    print("=" * 100)


if __name__ == "__main__":
    main()
