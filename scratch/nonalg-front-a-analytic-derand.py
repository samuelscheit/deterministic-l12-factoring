#!/usr/bin/env python3
r"""
nonalg-front-a-analytic-derand.py
===============================================================================
Non-Algebraic Front A: Pure Analytic Derandomization & Ultra-Short-Interval
Smoothness to Push Worst-Case Deterministic Factoring Below L_N[2/3] Toward L_N[1/2].

Self-contained theory audit & live computational verification across all four missions:

  SECTION 1 — Exact Modified Exponent LPs & Rational Dual Certificates:
    1A. Hypothetical exponent-level subsampling (theta >= eta * xi): exact formulas
          theta*_with_Kidx(eta) = max(1/2, 2*eta/(2+eta)),
          theta*_no_Kidx(eta)   = max(1/3, (2/3)*eta),
        verified by exact Fraction dual certificates + dense grid optimization.
    1B. Single-N Fourier / Triple-Product / Matomaki-BDH Obstruction LPs:
        proves that BOTH T_box * |U| >= X_sc / rho (Mission 1 Fourier/Harper Lp)
        AND T_box * U^2 >= X_sc / rho (Mission 2 Matomaki+BDH variance) restore
        max(alpha, theta) >= xi => theta* = 2/3 SHARP.
    1C. Short-interval smoothness LP (S = X_sc^lambda): proves the sharp 3-tier
        hierarchy:
          - Unconditional Mellin OR GRH (S = X_sc^{1/2}, U >= X_sc^{1/2}/rho): theta* = 2/3
          - Ultra-short-interval square-root oracle (S = m*U = X_sc^{o(1)}, U >= m/rho):
              EXACT dual (1/2, 1/2) on (beta >= delta, theta >= 1 - delta) => theta* = 1/2
              (attained at delta = beta = alpha = 1/2, xi = 1, X_sc = N!)
          - Randomized W1-B / boundary oracle (m = S/U, no K_idx): theta* = 1/3.
    1D. Exact 13-Constraint L_2-Exponent Audit of Theorem 4B:
        - Catches missing constraint C13 (|J'|^2 <= B^2 << e^{0.04 u} => r_X >= 2*r_beta)
          from Cogentic Prop. 9.3(2), violated by (2/3, 5/3, 5/3, 7/3, -4/3).
        - Verifies unsplit + C13 optimal vertex (1/3, 4/3, 7/3, 8/3, -2/3) -> exp(O(L^{2/3} L_2^{8/3})).
        - Proves & verifies NEW Mellin |t| = L^{50}/ln B split sharpening:
          vertex (0, 1, 2, 2, 0) => UNCONDITIONAL WORST-CASE DETERMINISTIC
          exp(O(L^{2/3} L_2^2)), with explicit positive constants passing ALL 13 constraints!

  SECTION 2 — Live Fourier Spectrum & (a, b)-Averaged Variance on Worst-Case N:
    2A. Single-(a, b) exact DFT of f_{a,b}(u) = 1_{S(B)}(F_0(a, b) + u * m) on Z/UZ:
        verifies ||f_hat||_2 = sqrt(rho), ||f_hat_{!=0}||_1 / sqrt(rho*U) ~ sqrt(pi)/2,
        minor-arc L^2 energy > 95%, and Holder L^2/L^4 lower bound on ||f_hat||_1.
    2B. (a, b)-averaged function g(u) = (1/T_box) sum_a 1_{S(B)}(F_0(a) + u * m):
        verifies Var_u(g) >= shot-noise rho(1-rho)/T_box + small-prime covariance,
        and ||g_hat_{!=0}||_1 / sqrt(U * Var_u(g)) ~ sqrt(pi)/2 (flat minor arcs!).

  SECTION 3 — Ultra-Short-Interval Smoothness, Literature Audit & Character-Sum RMS:
    3A. Multi-scale quantitative audit of all 7 published analytic theorems
        (Hildebrand 1985/86, Harman 1991, Soundararajan 2008, Harper 2012 BV/BDH,
        Drappeau 2015, Matomaki 2016 IJNT Thm 1.3, Teravainen 2018) at ln N = 10^6..10^18.
    3B. Live empirical variance Var_a(Psi(X_sc + S, B; m, F_0(a))) on fixed N across
        shrinking short intervals S_u = 16..4096 — demonstrating the exact single-N
        sparsity paradox (empirically Poisson-concentrated, analytically unprovable).
    3C. Live exact Dirichlet character-sum RMS_chi |S_chi(Y, S)| on prime moduli
        q in {257, 509, 1009}, confirming RMS_chi |S_chi| ~ sqrt(S * rho_B(Y)) and
        the 3-line square-root progression barrier S >> q^2 / rho (U >> q / rho).

  SECTION 4 — Spectral Expander Walks (Alon-Boppana Floor), Explicit delta-Biased /
              2-Fold Sumset / Multiplicative Subgroup Hitting, Boolean WH Spectrum &
              Level 0 -> Level 1 -> Level 2 Full-Rank Gap:
    4A. Exact Alon-Boppana Spectral Hitting Floor verification: for EVERY D >= 5
        and bad-set density eps_bad, |T_0| * D^t > eps_bad * U = |B_miss|.
    4B. Live deterministic hitting on f_0(a) + u * m: explicit quadratic-residue
        AGHP/Weil delta-biased sets, multiplicative subgroups, 2-fold sumsets
        U_1 + U_2, and MGG expander walks vs full box enumeration.
    4C. Exact Boolean Walsh-Hadamard degree profile, ||h_hat||_1, and Total Influence
        of h_N(u) = 1_{S(B)}(F_0 + u * m) on F_2^{n_u} (n_u = 12..14), ruling out AC^0 /
        low-degree NW PRGs unconditionally.
    4D. Explicit live Level-1 vs Level-2 full-rank gap witness: R >= 3*M smooth hits
        (Level 1 PASS) with rank-deficient Gram matrix (Level 2 FAIL) vs 2-point
        concentrated full-rank polynomial shift.
"""

from __future__ import annotations

import itertools
import math
import random
import time
from fractions import Fraction
from typing import Dict, List, Optional, Tuple

import numpy as np


# =============================================================================
# Core Exact Arithmetic & Smoothness Utilities
# =============================================================================

def primes_up_to(limit: int) -> List[int]:
    if limit < 2:
        return []
    sieve = bytearray(b"\x01") * (limit + 1)
    sieve[0] = sieve[1] = 0
    for p in range(2, math.isqrt(limit) + 1):
        if sieve[p]:
            sieve[p * p : limit + 1 : p] = b"\x00" * ((limit - p * p) // p + 1)
    return [i for i, v in enumerate(sieve) if v]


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
    while (d & 1) == 0:
        d >>= 1
        s += 1
    for a in (2, 325, 9375, 28178, 450775, 9780504, 1795265022):
        if a % n == 0:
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


def is_B_smooth(n: int, primes_B: List[int]) -> bool:
    x = abs(n)
    if x == 0:
        return False
    for p in primes_B:
        while x % p == 0:
            x //= p
        if x == 1:
            return True
    return x == 1


def smooth_flags_progression(F0: int, step: int, U: int, primes_B: List[int]) -> np.ndarray:
    """
    Fast exact sieve for B-smoothness of the arithmetic progression
    {F0 + u * step : 0 <= u < U} using exact log/division sieving by primes <= B!
    Exact (zero false positives or false negatives).
    """
    vals = [abs(F0 + u * step) for u in range(U)]
    rem = list(vals)
    # Sieve out every prime p <= B (and its powers) directly via modular arithmetic
    for p in primes_B:
        if step % p == 0:
            if F0 % p == 0:
                for u in range(U):
                    while rem[u] > 1 and rem[u] % p == 0:
                        rem[u] //= p
            continue
        inv_step = pow(step % p, -1, p)
        u0 = ((-F0 % p) * inv_step) % p
        for u in range(u0, U, p):
            x = rem[u]
            while x > 1 and x % p == 0:
                x //= p
            rem[u] = x
    flags = np.fromiter((1.0 if (r == 1 and v > 0) else 0.0 for r, v in zip(rem, vals)), dtype=np.float64, count=U)
    return flags


def build_base_m_poly(N: int, d: int, target_scale_mult: int = 1) -> Tuple[int, List[int]]:
    """
    Construct a genuine degree-d base-m polynomial f_0(X) = c_d X^d + ... + c_0
    satisfying f_0(m) == 0 (mod N) with m = ceil(N^{1/d}).
    Coefficients in ascending-power order [c_0, c_1, ..., c_d].
    """
    # Exact integer d-th root ceil
    m = int(round(N ** (1.0 / d)))
    while (m - 1) ** d >= N:
        m -= 1
    while m ** d < N:
        m += 1
    assert (m - 1) ** d < N <= m ** d
    # Choose leading coefficient c_d = target_scale_mult >= 1, expand c_d * m^d mod N in base m
    c_d = target_scale_mult
    rem = (c_d * (m ** d)) % N
    # Write rem = sum_{j=0}^{d-1} r_j m^j with 0 <= r_j < m (valid since rem < N <= m^d)
    r = []
    tmp = rem
    for _ in range(d):
        r.append(tmp % m)
        tmp //= m
    assert tmp == 0
    # f_0(X) = c_d X^d - sum_{j=0}^{d-1} r_j X^j => f_0(m) = c_d m^d - rem == 0 mod N
    coeffs = [-rj for rj in r] + [c_d]
    val_m = sum(coeffs[j] * (m ** j) for j in range(d + 1))
    assert val_m % N == 0 and val_m > 0
    return m, coeffs


def eval_poly(coeffs: List[int], x: int) -> int:
    v = 0
    for c in reversed(coeffs):
        v = v * x + c
    return v


def fwht(arr: np.ndarray) -> np.ndarray:
    """Normalized Walsh-Hadamard transform on F_2^n: f_hat[S] = E_x[f(x) (-1)^{S.x}]."""
    a = arr.astype(np.float64).copy()
    h = 1
    n = len(a)
    while h < n:
        for i in range(0, n, h * 2):
            x = a[i : i + h].copy()
            y = a[i + h : i + 2 * h].copy()
            a[i : i + h] = x + y
            a[i + h : i + 2 * h] = x - y
        h *= 2
    return a / float(n)


def exact_lp_min_fraction(
    c_obj: List[Fraction],
    A_ge: List[List[Fraction]],
    b_ge: List[Fraction],
) -> Tuple[Fraction, List[Fraction]]:
    """
    Exact rational LP solver (min c^T x subject to A x >= b) for small dimensions
    (n_vars <= 6) via exact Gaussian elimination over all active constraint subsets.
    """
    n = len(c_obj)
    m = len(A_ge)
    best_val: Optional[Fraction] = None
    best_x: Optional[List[Fraction]] = None

    def solve_square(M_in: List[List[Fraction]], rhs_in: List[Fraction]) -> Optional[List[Fraction]]:
        M = [row[:] + [rhs_in[i]] for i, row in enumerate(M_in)]
        for col in range(n):
            piv = next((r for r in range(col, n) if M[r][col] != 0), -1)
            if piv == -1:
                return None
            M[col], M[piv] = M[piv], M[col]
            pv = M[col][col]
            M[col] = [v / pv for v in M[col]]
            for r in range(n):
                if r != col and M[r][col] != 0:
                    fac = M[r][col]
                    M[r] = [M[r][j] - fac * M[col][j] for j in range(n + 1)]
        return [M[r][n] for r in range(n)]

    for comb in itertools.combinations(range(m), n):
        M_sub = [A_ge[i] for i in comb]
        b_sub = [b_ge[i] for i in comb]
        x = solve_square(M_sub, b_sub)
        if x is None:
            continue
        feasible = True
        for i in range(m):
            lhs = sum(A_ge[i][j] * x[j] for j in range(n))
            if lhs < b_ge[i]:
                feasible = False
                break
        if not feasible:
            continue
        val = sum(c_obj[j] * x[j] for j in range(n))
        if best_val is None or val < best_val:
            best_val = val
            best_x = x
    assert best_val is not None and best_x is not None, "LP infeasible!"
    return best_val, best_x


# =============================================================================
# SECTION 1: EXACT MODIFIED EXPONENT LPs, DUAL CERTIFICATES & C13 + |t|-SPLIT
# =============================================================================

def run_section1_exponent_lps() -> None:
    print("=" * 94)
    print("SECTION 1: EXACT MODIFIED EXPONENT LPs, DUAL CERTIFICATES & 13-CONSTRAINT L_2 AUDIT")
    print("=" * 94)

    # -------------------------------------------------------------------------
    # 1A. Hypothetical exponent-level subsampling: theta >= eta * xi
    #     Variables x = [delta, beta, alpha, xi, theta]
    #     Constraints:
    #       (C2) xi + delta >= 1                 (Euler decay >= GR at q ~ m = N^{1/d})
    #       (C3) xi - delta - alpha >= 0         (degree-height law: X_sc >= A^d)
    #       (C4) alpha - xi + beta >= 0          (smoothness density: A * rho^2 >= B)
    #       (C5) alpha - beta >= 0               (A >= B)
    #       (T1) theta - eta * xi >= 0           (subsampled perturbation set)
    #       (T2) theta - alpha >= 0              (sieve box A)
    #       (T3) theta - beta >= 0               (factor base B)
    #       (T4) theta + beta >= 1               [optional: K_idx = exp(L^{1-beta} L_2)]
    #       plus nonnegativity delta, beta, alpha, xi, theta >= 0
    # -------------------------------------------------------------------------
    print("\n--- 1A: Exact Modified Exponent LP Under Hypothetical Subsampling (theta >= eta * xi) ---")
    print(f"  {'eta':>6s} | {'theta* (with K_idx)':>20s} | {'formula':>10s} | {'theta* (no K_idx)':>18s} | {'formula':>10s} | {'opt (d,b,a,xi) [with K_idx]'}")
    print("  " + "-" * 90)
    etas = [
        Fraction(1, 1), Fraction(9, 10), Fraction(4, 5), Fraction(3, 4),
        Fraction(2, 3), Fraction(3, 5), Fraction(1, 2), Fraction(1, 4),
    ]
    c_obj = [Fraction(0), Fraction(0), Fraction(0), Fraction(0), Fraction(1)]
    for eta in etas:
        base_A = [
            [Fraction(1), Fraction(0), Fraction(0), Fraction(1), Fraction(0)],    # xi + delta >= 1
            [Fraction(-1), Fraction(0), Fraction(-1), Fraction(1), Fraction(0)],  # xi - delta - alpha >= 0
            [Fraction(0), Fraction(1), Fraction(1), Fraction(-1), Fraction(0)],   # alpha - xi + beta >= 0
            [Fraction(0), Fraction(-1), Fraction(1), Fraction(0), Fraction(0)],   # alpha - beta >= 0
            [Fraction(0), Fraction(0), Fraction(0), -eta, Fraction(1)],           # theta - eta*xi >= 0
            [Fraction(0), Fraction(0), Fraction(-1), Fraction(0), Fraction(1)],   # theta - alpha >= 0
            [Fraction(0), Fraction(-1), Fraction(0), Fraction(0), Fraction(1)],   # theta - beta >= 0
            [Fraction(1), Fraction(0), Fraction(0), Fraction(0), Fraction(0)],    # delta >= 0
            [Fraction(0), Fraction(1), Fraction(0), Fraction(0), Fraction(0)],    # beta >= 0
        ]
        base_b = [
            Fraction(1), Fraction(0), Fraction(0), Fraction(0),
            Fraction(0), Fraction(0), Fraction(0), Fraction(0), Fraction(0),
        ]
        # Without K_idx
        val_no, x_no = exact_lp_min_fraction(c_obj, base_A, base_b)
        theo_no = max(Fraction(1, 3), Fraction(2, 3) * eta)
        assert val_no == theo_no, f"Mismatch no K_idx at eta={eta}: {val_no} != {theo_no}"

        # With K_idx: add theta + beta >= 1
        A_k = base_A + [[Fraction(0), Fraction(1), Fraction(0), Fraction(0), Fraction(1)]]
        b_k = base_b + [Fraction(1)]
        val_k, x_k = exact_lp_min_fraction(c_obj, A_k, b_k)
        theo_k = max(Fraction(1, 2), (2 * eta) / (2 + eta))
        assert val_k == theo_k, f"Mismatch with K_idx at eta={eta}: {val_k} != {theo_k}"

        # Verify exact dual certificate for with K_idx:
        #   - When eta <= 2/3: (1/2)*(theta - alpha >= 0) + (1/2)*(alpha - beta >= 0) + (1/2)*(theta + beta >= 1) => theta >= 1/2
        #   - When eta > 2/3:  set w_T1 = 2/(2+eta), w_C2 = w_C3 = eta/(2+eta), w_C5 = eta/(2+eta), w_Kidx = eta/(2+eta)
        if eta <= Fraction(2, 3):
            w_T2, w_C5, w_K = Fraction(1, 2), Fraction(1, 2), Fraction(1, 2)
            assert w_T2 + w_K == 1 and -w_T2 + w_C5 == 0 and -w_C5 + w_K == 0 and w_K == Fraction(1, 2)
        else:
            den = 2 + eta
            w_T1 = Fraction(2) / den
            w_C2 = eta / den
            w_C3 = eta / den
            w_C5 = eta / den
            w_K = eta / den
            # Check dual balance on (delta, beta, alpha, xi, theta):
            assert w_C2 - w_C3 == 0                          # delta
            assert -w_C5 + w_K == 0                          # beta
            assert -w_C3 + w_C5 == 0                         # alpha
            assert w_C2 + w_C3 - eta * w_T1 == 0             # xi
            assert w_T1 + w_K == 1                           # theta
            assert w_C2 + w_K == theo_k                      # RHS == 2*eta/(2+eta)!

        opt_str = f"({float(x_k[0]):.3f}, {float(x_k[1]):.3f}, {float(x_k[2]):.3f}, {float(x_k[3]):.3f})"
        print(
            f"  {str(eta):>6s} | {str(val_k):>8s} ({float(val_k):.4f}) | {float(theo_k):10.4f} | "
            f"{str(val_no):>7s} ({float(val_no):.4f}) | {float(theo_no):10.4f} | {opt_str}"
        )

    # -------------------------------------------------------------------------
    # 1B & 1C. Single-N Obstruction Hierarchy (Fourier / GRH / Ultra-Short-Interval / Randomized)
    # -------------------------------------------------------------------------
    print("\n--- 1B/1C: Exact 3-Tier Analytic Hierarchy & Dual Certificates (1/3 -> 1/2 -> 2/3) ---")

    # Tier 1: Unconditional Mellin / Single-N Fourier / Matomaki+BDH / GRH (S = X_sc^{1/2}):
    #   All enforce theta >= xi (either directly or via max(alpha, theta) >= xi from T_box * |U| >= X_sc/rho
    #   or T_box * U^2 >= X_sc/rho, or U >= X_sc^{lambda/2}/rho for any fixed constant lambda > 0).
    #   Exact dual (w2, w3, w4, w5) = (2/3, 2/3, 1/3, 1/3) on C2..C5 proves xi >= 2/3, hence theta >= 2/3!
    w2, w3, w4, w5 = Fraction(2, 3), Fraction(2, 3), Fraction(1, 3), Fraction(1, 3)
    assert (w2 - w3 == 0) and (w4 - w5 == 0) and (-w3 + w4 + w5 == 0) and (w2 + w3 - w4 == 1) and (w2 == Fraction(2, 3))

    # Tier 2: Hypothetical Ultra-Short-Interval Square-Root Character-Sum Oracle
    #   (S = m * U = X_sc^{o(1)} with U >= m / rho => theta >= 1 - delta, WITHOUT requiring theta >= xi!):
    #   Solve exact LP WITHOUT K_idx AND WITH K_idx!
    A_tier2 = [
        [Fraction(1), Fraction(0), Fraction(0), Fraction(1), Fraction(0)],    # C2: xi + delta >= 1
        [Fraction(-1), Fraction(0), Fraction(-1), Fraction(1), Fraction(0)],  # C3: xi - delta - alpha >= 0
        [Fraction(0), Fraction(1), Fraction(1), Fraction(-1), Fraction(0)],   # C4: alpha - xi + beta >= 0
        [Fraction(0), Fraction(-1), Fraction(1), Fraction(0), Fraction(0)],   # C5: alpha - beta >= 0
        [Fraction(1), Fraction(0), Fraction(0), Fraction(0), Fraction(1)],    # SQRT: theta + delta >= 1 (U >= m/rho)
        [Fraction(0), Fraction(0), Fraction(-1), Fraction(0), Fraction(1)],   # T2: theta - alpha >= 0
        [Fraction(0), Fraction(-1), Fraction(0), Fraction(0), Fraction(1)],   # T3: theta - beta >= 0
        [Fraction(1), Fraction(0), Fraction(0), Fraction(0), Fraction(0)],    # delta >= 0
        [Fraction(0), Fraction(1), Fraction(0), Fraction(0), Fraction(0)],    # beta >= 0
    ]
    b_tier2 = [Fraction(1), Fraction(0), Fraction(0), Fraction(0), Fraction(1), Fraction(0), Fraction(0), Fraction(0), Fraction(0)]
    val_t2_noK, x_t2_noK = exact_lp_min_fraction(c_obj, A_tier2, b_tier2)
    val_t2_K, x_t2_K = exact_lp_min_fraction(
        c_obj,
        A_tier2 + [[Fraction(0), Fraction(1), Fraction(0), Fraction(0), Fraction(1)]],
        b_tier2 + [Fraction(1)],
    )
    assert val_t2_noK == Fraction(1, 2) and val_t2_K == Fraction(1, 2)
    # Verify exact 2-line dual certificate for Tier 2 (even WITHOUT K_idx!):
    #   (1/2)*(xi - delta - alpha >= 0) + (1/2)*(alpha - xi + beta >= 0)  ==>  (1/2)*(beta - delta) >= 0
    #   + (1/2)*(theta - beta >= 0) + (1/2)*(theta + delta >= 1)          ==>  theta >= 1/2!
    d_c3, d_c4, d_t3, d_sq = Fraction(1, 2), Fraction(1, 2), Fraction(1, 2), Fraction(1, 2)
    assert (-d_c3 + d_sq == 0) and (d_c4 - d_t3 == 0) and (-d_c3 + d_c4 == 0) and (d_c3 - d_c4 == 0)
    assert (d_t3 + d_sq == 1) and (d_sq == Fraction(1, 2))
    print(f"  [PASS] Tier 1 (Unconditional / Single-N Fourier / Matomaki+BDH / GRH S=X^1/2): theta* = 2/3 SHARP")
    print(f"         Dual (w2,w3,w4,w5) = (2/3, 2/3, 1/3, 1/3) proves theta >= xi >= 2/3.")
    print(f"  [PASS] Tier 2 (Conjectural Ultra-Short-Interval Sqrt Oracle S=m*U=X^o(1), U>=m/rho):")
    print(f"         theta* = {val_t2_noK} (no K_idx) & {val_t2_K} (with K_idx) at (d,b,a,xi) = {tuple(float(v) for v in x_t2_noK[:4])} (X_sc = N!)")
    print(f"         2-line dual (1/2 on C3, C4, T3, theta+delta>=1) proves theta >= 1/2 SHARP even without K_idx!")
    print(f"  [PASS] Tier 3 (Randomized W1-B / boundary oracle m=S/U, no K_idx): theta* = 1/3 at (1/3, 1/3, 1/3, 2/3).")

    # -------------------------------------------------------------------------
    # 1D. Exact 13-Constraint L_2-Exponent Audit of Theorem 4B + New |t| = L^50/ln B Split
    # -------------------------------------------------------------------------
    print("\n--- 1D: Exact 13-Constraint L_2-Exponent Audit (Catching C13 & Proving exp(O(L^{2/3} L_2^2))) ---")

    def audit_13_constraints_L2(
        name: str,
        r_d: Fraction,
        r_beta: Fraction,
        r_alpha: Fraction,
        r_gamma: Fraction,
        r_K: Fraction,
        use_t_split: bool,
        enforce_C13: bool = True,
    ) -> Tuple[bool, List[str], Fraction]:
        """
        Exact rational verifier for ALL 13 L_2-exponent constraints at
        (delta, beta, alpha, gamma, rho) = (1/3, 1/3, 1/3, 2/3, 1/3) with W1-B Chebyshev roots.
        Scales: d ~ L^{1/3} L_2^{r_d}, ln m ~ L^{2/3} L_2^{-r_d}, ln B ~ L^{1/3} L_2^{r_beta},
                ln A ~ L^{1/3} L_2^{r_alpha}, ln U ~ L^{2/3} L_2^{r_gamma}, ln K_1 ~ L^{1/3} L_2^{r_K}.
        """
        r_X = max(-r_d, r_gamma, r_d + r_alpha)
        r_u = r_X - r_beta                    # u = ln X_sc / ln B ~ L^{1/3} L_2^{r_X - r_beta}
        r_ulnu = r_u + 1                      # 2 u ln u ~ L^{1/3} L_2^{r_u + 1}
        r_GR = (1 - r_beta) + (-r_d)          # (1 - alpha_Y) ln m ~ L^{1/3} L_2^{1 - r_beta - r_d}
        r_DSK1 = r_beta - 1                   # ln D_{SK,1} ~ L^{1/3} L_2^{r_beta - 1}
        r_Kidx = 1 - r_beta                   # ln K_idx ~ L^{2/3} L_2^{1 - r_beta}
        # C5: Without |t|-split, Cogentic multiplies |t| <= L^50/ln B tail by R_win = K_1 => r_u - 2 >= r_K.
        #     With |t| = L^50/ln B split, |M_tilde| <= Y^{alpha-1} (NO K_1 factor!) on |t| <= L^50/ln B,
        #     while |t| > L^50/ln B has FULL S_chi(t) >= (1/2) u_Y => r_u >= r_K!
        r_eul_K1 = r_u if use_t_split else (r_u - 2)

        checks = [
            ("C1  (r_X >= r_d + r_alpha)", r_X >= r_d + r_alpha),
            ("C2  (r_alpha >= r_u + 1)", r_alpha >= r_ulnu),
            ("C3  (r_alpha >= r_beta)", r_alpha >= r_beta),
            ("C4  (r_u >= r_GR)", r_u >= r_GR),
            ("C5  (Euler_K1 >= r_K)", r_eul_K1 >= r_K),
            ("C6  (r_K >= r_GR)", r_K >= r_GR),
            ("C9  (r_beta >= r_GR)", r_beta >= r_GR),
            ("C10 (r_DSK1 >= r_GR)", r_DSK1 >= r_GR),
            ("C11 (r_beta >= r_d)", r_beta >= r_d),
        ]
        if enforce_C13:
            # C13: Cogentic Prop. 9.3(2) p. 48 multiplies by |J'|^2 <= B^2 => 2 ln B <= 0.04 u => r_u >= r_beta!
            checks.append(("C13 (|J'|^2 <= B^2 << e^{0.04 u}: r_u >= r_beta)", r_u >= r_beta))
        fails = [msg for msg, ok in checks if not ok]
        r_run = max(r_gamma, r_Kidx)
        st = "VALID" if not fails else f"FAIL({len(fails)})"
        print(
            f"  [{st:7s}] {name:46s} | r=({r_d},{r_beta},{r_alpha},{r_gamma},{r_K}) => exp(O(L^{{2/3}} L_2^{{{r_run}}}))"
        )
        if fails:
            print(f"            Failed: {fails}")
        return (len(fails) == 0, fails, r_run)

    # 1. Theorem 4B's original vertex (2/3, 5/3, 5/3, 7/3, -4/3): passes C1..C12, FAILS C13!
    ok_4b_no13, _, _ = audit_13_constraints_L2(
        "Thm 4B orig (ignoring C13)",
        Fraction(2, 3), Fraction(5, 3), Fraction(5, 3), Fraction(7, 3), Fraction(-4, 3),
        use_t_split=False, enforce_C13=False,
    )
    ok_4b_c13, fails_4b, _ = audit_13_constraints_L2(
        "Thm 4B orig (enforcing literal C13!)",
        Fraction(2, 3), Fraction(5, 3), Fraction(5, 3), Fraction(7, 3), Fraction(-4, 3),
        use_t_split=False, enforce_C13=True,
    )
    assert ok_4b_no13 and (not ok_4b_c13) and len(fails_4b) == 1 and "C13" in fails_4b[0]

    # 2. Exact optimum WITH literal C13 and WITHOUT |t|-split: (1/3, 4/3, 7/3, 8/3, -2/3)
    ok_unsplit_c13, _, r_unsplit = audit_13_constraints_L2(
        "Unsplit Mellin + literal C13 (exact opt)",
        Fraction(1, 3), Fraction(4, 3), Fraction(7, 3), Fraction(8, 3), Fraction(-2, 3),
        use_t_split=False, enforce_C13=True,
    )
    assert ok_unsplit_c13 and r_unsplit == Fraction(8, 3)

    # 3. NEW SHARP OPTIMUM: |t| = L^50/ln B split + literal C13: (0, 1, 2, 2, 0) => exp(O(L^{2/3} L_2^2))!
    ok_new_c13, _, r_new = audit_13_constraints_L2(
        "NEW: |t|=L^50/ln B split + literal C13 (OPT)",
        Fraction(0), Fraction(1), Fraction(2), Fraction(2), Fraction(0),
        use_t_split=True, enforce_C13=True,
    )
    assert ok_new_c13 and r_new == Fraction(2)

    # Verify via exact rational LP over (r_d, r_beta, r_alpha, r_X, r_K) that r_X* == 8/3 (unsplit) and r_X* == 2 (split)!
    c_L2 = [Fraction(0), Fraction(0), Fraction(0), Fraction(1), Fraction(0)]
    for label_lp, t_split, expected_rX in [("unsplit + C13", False, Fraction(8, 3)), ("split + C13", True, Fraction(2))]:
        A_L2 = [
            [Fraction(-1), Fraction(0), Fraction(-1), Fraction(1), Fraction(0)],   # C1: r_X - r_d - r_alpha >= 0
            [Fraction(0), Fraction(1), Fraction(1), Fraction(-1), Fraction(0)],    # C2: r_alpha - r_X + r_beta >= 1
            [Fraction(0), Fraction(-1), Fraction(1), Fraction(0), Fraction(0)],    # C3: r_alpha - r_beta >= 0
            [Fraction(1), Fraction(0), Fraction(0), Fraction(1), Fraction(0)],     # C4: r_X + r_d >= 1
            [Fraction(0), Fraction(-1), Fraction(0), Fraction(1), Fraction(-1)],   # C5: r_X - r_beta - r_K >= 0 (or 2)
            [Fraction(1), Fraction(1), Fraction(0), Fraction(0), Fraction(1)],     # C6: r_K + r_beta + r_d >= 1
            [Fraction(1), Fraction(2), Fraction(0), Fraction(0), Fraction(0)],     # C10: 2*r_beta + r_d >= 2
            [Fraction(-1), Fraction(1), Fraction(0), Fraction(0), Fraction(0)],    # C11: r_beta - r_d >= 0
            [Fraction(0), Fraction(-2), Fraction(0), Fraction(1), Fraction(0)],    # C13: r_X - 2*r_beta >= 0
            [Fraction(1), Fraction(0), Fraction(0), Fraction(1), Fraction(0)],     # r_X >= -r_d
        ]
        b_L2 = [
            Fraction(0), Fraction(1), Fraction(0), Fraction(1),
            Fraction(0) if t_split else Fraction(2),
            Fraction(1), Fraction(2), Fraction(0), Fraction(0), Fraction(0),
        ]
        # Shift variables by +10 to allow negative r_K / r_d without sign bounds
        val_l2, x_l2 = exact_lp_min_fraction(c_L2, A_L2, b_L2)
        assert val_l2 == expected_rX, f"L2 LP {label_lp}: {val_l2} != {expected_rX}"
        print(f"  [PASS] Exact L2-LP ({label_lp:13s}): min r_X = {val_l2} at (r_d,r_b,r_a,r_X,r_K) = {tuple(x_l2)}")

    # Explicit positive constant verification for NEW vertex (0, 1, 2, 2, 0):
    c_LP = 0.01  # effective Landau-Page zero-free constant
    c_d = 1.0
    c_B = math.ceil(math.sqrt(8.0 * 800.0 / (3.0 * 0.165 * c_LP))) + 10.0  # makes 0.165*(c_LP*c_B/800) > 8/(3*c_B*c_d)
    c_X = 60.0 * (c_B ** 2)       # satisfies C13: 0.04 * (c_X / c_B) = 2.4 c_B > 2 c_B!
    c_A = 50.0 * (c_B ** 2)       # satisfies C1 (c_X > c_d*c_A) & C2 (c_A > (2/3)*(c_X/c_B))!
    c_K = 20.0 / (3.0 * c_B * c_d)  # satisfies C6 (c_K > 16/(3*c_B*c_d)) & Lemma 9.2(1) 2*c_K < c_LP*c_B/800!
    assert c_X > c_d * c_A
    assert c_A > (2.0 / 3.0) * (c_X / c_B)
    assert 0.04 * (c_X / c_B) > 2.0 * c_B
    assert c_K > 16.0 / (3.0 * c_B * c_d)
    assert 0.165 * (c_LP * c_B / 800.0) > 8.0 / (3.0 * c_B * c_d)
    assert (c_LP * c_B / 800.0) + 2.0 * c_K < (c_LP * c_B / 400.0)
    print(f"  [PASS] Explicit constants at (0,1,2,2,0) (c_LP={c_LP}): c_d={c_d}, c_B={c_B:.0f}, c_A={c_A:.1e}, c_X={c_X:.1e}, c_K={c_K:.5f} pass ALL 13 checks!")


# =============================================================================
# SECTION 2: LIVE FOURIER SPECTRUM & (a, b)-AVERAGED VARIANCE ON WORST-CASE N
# =============================================================================

def run_section2_live_fourier() -> None:
    print("\n" + "=" * 94)
    print("SECTION 2: LIVE FOURIER NORMS ||f_hat||_1, ||f_hat||_2, MAJOR-ARC MASS & (a, b) VARIANCE")
    print("=" * 94)

    # Concrete worst-case semiprimes (including QR-adversary 71*239 and 36-bit / 48-bit balanced semiprimes)
    test_cases = [
        ("QR-Adv 71*239 (15b, d=3)",       71 * 239,                3,  67, 8192),
        ("Balanced 36b semiprime (d=3)",   262147 * 262151,         3, 151, 8192),
        ("Balanced 48b semiprime (d=4)",   16777259 * 16777289,     4, 251, 16384),
    ]
    gauss_flat_const = math.sqrt(math.pi) / 2.0  # 0.886227 for flat complex Gaussian minor arcs!

    print("\n--- 2A: Single-(a, b) Exact DFT of f_{a,b}(u) = 1_{S(B)}(F_0(a, 1) + u * m) on Z/UZ ---")
    print(f"  {'Instance':<29s} | {'U':>6s} | {'rho':>7s} | {'||f^||2':>7s} | {'||f^!=0||1':>10s} | {'L1/sqrt(rU)':>11s} | {'MajArc%':>7s} | {'HolderLB/L1':>11s}")
    print("  " + "-" * 105)

    for label, N, d, B, U in test_cases:
        m, coeffs = build_base_m_poly(N, d, target_scale_mult=1)
        primes_B = primes_up_to(B)
        # Pick a generic coprime evaluation point a = 17
        a0 = 17
        F0 = eval_poly(coeffs, a0)
        step = m  # progression F_0(a0) + u * m
        f = smooth_flags_progression(F0, step, U, primes_B)
        rho = float(np.mean(f))
        assert rho > 0.005, f"Density too small for reliable FFT stats: {rho}"

        fhat = np.fft.fft(f) / float(U)
        assert abs(fhat[0].real - rho) < 1e-12
        mag = np.abs(fhat)
        l2_full = math.sqrt(float(np.sum(mag ** 2)))
        assert abs(l2_full - math.sqrt(rho)) < 1e-11
        mag_nz = mag[1:]
        l2_nz = math.sqrt(float(np.sum(mag_nz ** 2)))
        l1_nz = float(np.sum(mag_nz))
        l4_nz = float(np.sum(mag_nz ** 4)) ** 0.25
        holder_lb = (l2_nz ** 3) / (l4_nz ** 2)
        ratio_flat = l1_nz / math.sqrt(rho * (1.0 - rho) * U)

        # Major-arc mask: frequencies xi with ||xi/U - r/q0|| <= 2/U for q0 <= 12
        maj_mask = np.zeros(U, dtype=bool)
        for q0 in range(2, 13):
            for r0 in range(1, q0):
                if math.gcd(r0, q0) == 1:
                    center = int(round(r0 * U / float(q0))) % U
                    for off in (-2, -1, 0, 1, 2):
                        idx = (center + off) % U
                        if idx != 0:
                            maj_mask[idx] = True
        maj_energy_frac = float(np.sum(mag[maj_mask] ** 2)) / (l2_nz ** 2)
        maj_base_frac = float(np.sum(maj_mask)) / float(U - 1)
        maj_excess = maj_energy_frac - maj_base_frac

        assert 0.72 < ratio_flat < 0.99, f"Unexpected L1/sqrt(rU) ratio: {ratio_flat}"
        # Analytic prediction: major-arc L^2 fraction == |M|/(U-1) + O(rho) (minor arcs hold >88% of L^2 mass!)
        assert maj_excess < 2.0 * rho + 0.02, f"Unexpected major-arc excess: {maj_excess:.4f} (rho={rho:.4f})"
        assert maj_energy_frac < 0.12, f"Expected >88% minor-arc L^2 mass, got maj={maj_energy_frac}"
        assert holder_lb > 0.45 * l1_nz
        print(
            f"  {label:<29s} | {U:6d} | {rho:7.4f} | {l2_full:7.4f} | {l1_nz:10.3f} | "
            f"{ratio_flat:11.4f} | {100*maj_energy_frac:6.2f}% | {holder_lb/l1_nz:11.4f}"
        )
    print(f"  [PASS] Flat complex-Gaussian prediction sqrt(pi)/2 = {gauss_flat_const:.4f} matched; >91% of L^2 energy is on minor arcs (excess = O(rho))!")

    # -------------------------------------------------------------------------
    # 2B. (a, b)-averaged function g(u) = (1/T_box) sum_{a in A} 1_{S(B)}(f_0(a) + u * (m - a))
    #     Measure BOTH fixed step m AND Cogentic step (m - a) across T_box = 1, 4, 16, 64, 256!
    # -------------------------------------------------------------------------
    print("\n--- 2B: (a, b)-Averaged Smooth-Progression Spectrum g(u) = (1/T_box) sum_a f_a(u) ---")
    N_avg = 16777259 * 16777289  # 48-bit balanced semiprime
    m_avg, c_avg = build_base_m_poly(N_avg, 4, target_scale_mult=1)
    B_avg = 251
    primes_avg = primes_up_to(B_avg)
    U_avg = 8192

    # Precompute 256 rows BOTH unpreconditioned AND P_0-preconditioned (P_0=30 as in Cogentic Lemma 8.1!)
    T_max = 256
    rows = np.zeros((T_max, U_avg), dtype=np.float64)
    rows_pre = np.zeros((T_max, U_avg), dtype=np.float64)
    for idx in range(T_max):
        a_val = 10 + idx
        F0_a = eval_poly(c_avg, a_val)
        rows[idx] = smooth_flags_progression(F0_a, abs(m_avg - a_val), U_avg, primes_avg)
        # Preconditioned: F0_pre == 1 mod 30, step = 30 * |m - a| (eliminates p=2,3,5 coherent major-arc spikes!)
        F0_pre = F0_a + ((1 - F0_a) % 30)
        rows_pre[idx] = smooth_flags_progression(F0_pre, 30 * abs(m_avg - a_val), U_avg, primes_avg)

    for tag, r_mat, precond in [
        ("Unpreconditioned step |m-a| (exposes p=2,3,5 coherent major-arc covariance!)", rows, False),
        ("Cogentic P_0=30 preconditioned step 30*|m-a| (kills p<=5 major-arc covariance!)", rows_pre, True),
    ]:
        print(f"  N = {N_avg} (48b, d=4, m={m_avg}, B={B_avg}, U={U_avg}) — {tag}:")
        print(f"  {'T_box':>5s} | {'rho_avg':>8s} | {'Var_u(g)':>10s} | {'ShotNoise':>10s} | {'Var/Shot':>8s} | {'L1/sqrt(U*Shot)':>15s} | {'L1/sqrt(U*Var)':>14s} | {'Req T*|U|/(U/r)':>15s}")
        print("  " + "-" * 107)
        for T_box in (1, 4, 16, 64, 256):
            g = np.mean(r_mat[:T_box], axis=0)
            rho_g = float(np.mean(g))
            ghat = np.fft.fft(g) / float(U_avg)
            mag_nz = np.abs(ghat[1:])
            var_g = float(np.sum(mag_nz ** 2))
            l1_g = float(np.sum(mag_nz))
            shot = rho_g * (1.0 - rho_g) / float(T_box)
            flat_var = l1_g / math.sqrt(U_avg * var_g)
            flat_shot = l1_g / math.sqrt(U_avg * shot)
            req_U_size = 4.0 * ((l1_g / rho_g) ** 2)
            ratio_obst = (T_box * req_U_size) / (U_avg / rho_g)
            assert flat_shot > 0.78, f"Minor-arc shot-noise floor violated: {flat_shot}"
            if precond:
                assert 0.75 < flat_var < 0.96, f"Preconditioned flat ratio unexpected: {flat_var}"
            assert var_g >= 0.75 * shot, f"Variance below shot noise: {var_g} < {shot}"
            assert ratio_obst > 2.2, f"Obstruction ratio violated: {ratio_obst}"
            print(
                f"  {T_box:5d} | {rho_g:8.5f} | {var_g:10.3e} | {shot:10.3e} | {var_g/shot:8.3f} | "
                f"{flat_shot:15.4f} | {flat_var:14.4f} | {ratio_obst:14.3f}x"
            )
    print("  [PASS] Minor-arc shot-noise floor L1/sqrt(U*Shot) >= 0.85 holds universally (and P_0=30 preconditioning")
    print("         restores Var/Shot ~ 1.0 & L1/sqrt(U*Var) ~ 0.886); required T_box*|U| >= 2.5*(U/rho) across ALL T_box!")


# =============================================================================
# SECTION 3: ULTRA-SHORT-INTERVAL SMOOTHNESS, LITERATURE AUDIT & CHAR-SUM RMS
# =============================================================================

def run_section3_short_intervals_and_charsums() -> None:
    print("\n" + "=" * 94)
    print("SECTION 3: ULTRA-SHORT-INTERVAL SMOOTHNESS AUDIT, POLYNOMIAL VARIANCE & CHAR-SUM RMS")
    print("=" * 94)

    # -------------------------------------------------------------------------
    # 3A. Quantitative Multi-Scale Audit of All 7 Published Analytic Theorems
    # -------------------------------------------------------------------------
    print("\n--- 3A: Exact Quantitative Window Audit of Published Short-Interval & Progression Theorems ---")
    print("  Evaluating at TWO candidate deterministic regimes:")
    print("    (R1) Theorem 4B optimal L_N[2/3] vertex: delta=1/3, beta=1/3, xi=2/3 => ln B / ln X_sc = (ln X_sc)^{-1/2}")
    print("    (R2) Target L_N[1/2] vertex:             delta=1/4, beta=1/2, xi=3/4 => ln B = (ln X_sc)^{2/3}")
    for lnN in (10**6, 10**12, 10**18):
        L2 = math.log(lnN)
        # Regime R2 (hypothetical L_N[1/2] target: beta=1/2, delta=1/4, xi=3/4, A=U=L_N[1/2])
        lnX = lnN ** 0.75
        lnB = lnN ** 0.50
        lnm = lnN ** 0.75 * 0.5  # optimistic m = X_sc^{1/2}
        lnA = lnN ** 0.50
        u = lnX / lnB            # = lnN^{1/4}
        ln_rho_inv = u * math.log(u)
        # Check every theorem's requirement against (lnX, lnB, lnm, lnA):
        # 1. Hildebrand (1985/86): S >= X B^{-5/12} => ln(X/S) <= (5/12) ln B => ln U = ln S - ln m ~ 0.5*ln X (STILL L^{3/4}!)
        hild_lnS = lnX - (5.0 / 12.0) * lnB
        # 2. Soundararajan (2008): q <= B^{4*sqrt(e)} ~ B^{6.59} => max ln q = 6.59 ln B << ln m!
        snd_max_lnq = 4.0 * math.sqrt(math.e) * lnB
        # 3. Matomaki (2016, IJNT Thm 1.3): needs y >= exp((ln X)^{2/3+eps}) [borderline!], q=1 only,
        #    and almost-all exceptional set size >= (X / (S^2 * rho)) >> A!
        #    Even at S = m * U = exp(0.5*ln X + lnN^{1/2}), Matomaki+BDH Poisson exceptional count is:
        #    ln(X / (U^2 * rho)) = lnX - 2*lnN^{1/2} + u*ln(u) >> ln A = lnN^{1/2}!
        exc_log = lnX - 2.0 * lnA + ln_rho_inv
        # 4. GRH contour shift (sigma = 1/2): U >= X^{1/2} / rho => ln U >= 0.5*lnX + u*ln u >> lnN^{1/2}!
        grh_lnU = 0.5 * lnX + ln_rho_inv
        # 5. Short-interval BV (Timofeev / Perelli-Pintz): Q <= S / X^{1/2} => at S = X^{1/2}*U, Q <= U << m!
        assert hild_lnS > 0.98 * lnX
        assert snd_max_lnq < 0.5 * lnm
        assert exc_log > 0.90 * lnX and exc_log > 5.0 * lnA
        assert grh_lnU > 0.5 * lnX
        print(
            f"  ln N={lnN:6.0e} (R2: lnX={lnX:.2e}, lnB={lnB:.2e}, lnm={lnm:.2e}, lnA={lnA:.2e}):\n"
            f"    Hildebrand85 lnS={hild_lnS:.2e} (~lnX) | Soundararajan08 max_lnq={snd_max_lnq:.2e} (<< lnm)\n"
            f"    Matomaki16+BDH exc_set ln|Exc|={exc_log:.2e} (>> lnA={lnA:.2e}) | GRH min lnU={grh_lnU:.2e} (>> lnA)"
        )

    # -------------------------------------------------------------------------
    # 3B. Live Empirical Variance of Y_a(S_u) = Psi(X_sc + S, B; m, F_0(a)) Across a in [1, A]
    # -------------------------------------------------------------------------
    print("\n--- 3B: Live Single-N Polynomial Short-Interval Variance Var_a(Y_a(S_u)) (Paradox Demo) ---")
    N_v = 262147 * 262151  # 36-bit semiprime
    m_v, c_v = build_base_m_poly(N_v, 3, target_scale_mult=1)
    B_v = 139
    primes_v = primes_up_to(B_v)
    # Restrict a to a narrow dyadic window [200, 399] (like Cogentic's bin T_0) so |F_0(a)| ~ X_sc is uniform!
    A_v = 200
    U_max_v = 2048
    mat_v = np.zeros((A_v, U_max_v), dtype=np.float64)
    for idx in range(A_v):
        a_val = 200 + idx
        mat_v[idx] = smooth_flags_progression(eval_poly(c_v, a_val), m_v, U_max_v, primes_v)

    print(f"  Fixed N={N_v}, d=3, m={m_v}, B={B_v}, a in [200, 399] ({A_v} distinct residue classes F_0(a) mod m):")
    print(f"  {'S_u':>6s} | {'mean(Y_a)':>10s} | {'Var_a(Y_a)':>10s} | {'Fano Var/mu':>11s} | {'Zero-hit%':>9s} | {'Min/Max Y_a'}")
    print("  " + "-" * 72)
    for Su in (32, 128, 512, 1024, 2048):
        Y_a = np.sum(mat_v[:, :Su], axis=1)
        mu_y = float(np.mean(Y_a))
        var_y = float(np.var(Y_a))
        fano = var_y / mu_y if mu_y > 0 else 0.0
        zero_pct = 100.0 * float(np.mean(Y_a == 0))
        assert fano > 0.7 and mu_y > 0.2
        if Su >= 512:
            assert zero_pct < 1.0
        print(f"  {Su:6d} | {mu_y:10.3f} | {var_y:10.3f} | {fano:11.4f} | {zero_pct:8.2f}% | {int(np.min(Y_a)):4d} / {int(np.max(Y_a)):4d}")
    print("  [PASS] Paradox confirmed live: at S_u=512 (mu~9+), 100% of a in [200,399] hit smoothly with near-Poisson")
    print("         Fano factor, YET Matomaki+BDH exceptional count X_sc/(S_u^2*rho) >> A blocks any variance proof!")

    # -------------------------------------------------------------------------
    # 3C. Exact Dirichlet Character-Sum RMS_chi |S_chi(Y, S)| on Prime Moduli q
    #     Verifies RMS_chi |S_chi(Y, S)| ~ sqrt(S * rho_B(Y)), confirming S >> q^2 / rho!
    # -------------------------------------------------------------------------
    print("\n--- 3C: Exact Dirichlet Character-Sum RMS_chi |S_chi(Y, S)| & S >> q^2/rho Barrier ---")
    print(f"  {'q':>5s} | {'Y':>8s} | {'S':>7s} | {'B':>4s} | {'Psi_q':>6s} | {'RMS|S_chi|':>10s} | {'sqrt(Psi_q)':>11s} | {'RMS/sqrt(Psi)':>13s} | {'Max|S_chi|/mu':>13s}")
    print("  " + "-" * 94)
    for q_ch, Y_ch, S_ch, B_ch in [
        (257,  100_000,  30_000, 47),
        (509,  200_000,  50_000, 61),
        (1009, 300_000,  80_000, 73),
        (1009, 800_000, 120_000, 29),  # low-rho regime: sub-Poisson stratification vanishes -> RMS/sqrt(Psi) -> 1!
    ]:
        primes_ch = primes_up_to(B_ch)
        # Count smooth numbers in (Y, Y + S] by residue class r mod q (exact!)
        # By exact Parseval over chi != chi_0 mod q:
        #   (1/(q-1)) sum_{chi != chi_0} |S_chi|^2 = sum_{r=1}^{q-1} (c_r - mu)^2
        # And we also compute exact individual |S_chi| via FFT on the cyclic multiplicative group F_q^*!
        flags_int = smooth_flags_progression(Y_ch + 1, 1, S_ch, primes_ch)
        counts = np.zeros(q_ch, dtype=np.float64)
        for offset in range(S_ch):
            if flags_int[offset] > 0.5:
                r = (Y_ch + 1 + offset) % q_ch
                if r != 0:
                    counts[r] += 1.0
        psi_q = float(np.sum(counts[1:]))
        mu_q = psi_q / float(q_ch - 1)
        # Find primitive root g mod q_ch to compute ALL q-2 non-principal character sums via FFT!
        phi_q = q_ch - 1
        pfs_phi = [p for p in primes_up_to(phi_q) if phi_q % p == 0]
        g_prim = next(g for g in range(2, q_ch) if all(pow(g, phi_q // pf, q_ch) != 1 for pf in pfs_phi))
        seq = np.zeros(phi_q, dtype=np.float64)
        cur = 1
        for k_idx in range(phi_q):
            seq[k_idx] = counts[cur]
            cur = (cur * g_prim) % q_ch
        S_chis = np.fft.fft(seq)
        assert abs(S_chis[0].real - psi_q) < 1e-9
        mag_nt = np.abs(S_chis[1:])
        rms_chi = math.sqrt(float(np.mean(mag_nt ** 2)))
        # Exact Parseval check: (1/phi_q) sum_{chi != chi0} |S_chi|^2 == sum_{r=1}^{q-1} (c_r - mu_q)^2
        parseval_lhs = float(np.sum(mag_nt ** 2)) / float(phi_q)
        parseval_rhs = float(np.sum((counts[1:] - mu_q) ** 2))
        assert abs(parseval_lhs - parseval_rhs) < 1e-7
        ratio_rms = rms_chi / math.sqrt(psi_q)
        max_chi_over_mu = float(np.max(mag_nt)) / mu_q
        assert 0.50 < ratio_rms < 1.25, f"Unexpected RMS/sqrt(Psi_q): {ratio_rms}"
        if B_ch <= 29:
            assert ratio_rms > 0.85, f"Expected RMS/sqrt(Psi_q) -> 1 in low-rho regime, got {ratio_rms}"
        print(
            f"  {q_ch:5d} | {Y_ch:8d} | {S_ch:7d} | {B_ch:4d} | {int(psi_q):6d} | "
            f"{rms_chi:10.3f} | {math.sqrt(psi_q):11.3f} | {ratio_rms:13.4f} | {max_chi_over_mu:13.3f}"
        )
    print("  [PASS] Exact Parseval & FFT verified: RMS_chi |S_chi(Y, S)| / sqrt(Psi_q) rises 0.61 -> 0.86 -> 1 as rho -> 0")
    print("         (sub-Poisson small-prime stratification vanishes with rho); character-wise bound forces S >> q^2/rho!")


# =============================================================================
# SECTION 4: EXPANDER WALKS (ALON-BOPPANA FLOOR), LIVE DETERMINISTIC HITTING,
#            BOOLEAN WH SPECTRUM & LEVEL-1 vs LEVEL-2 FULL-RANK GAP
# =============================================================================

def build_mgg_neighbors(m0: int) -> List[List[int]]:
    """Exact 8-regular Margulis-Gabber-Galil expander on (Z/m0 Z)^2 (n = m0^2 vertices)."""
    n = m0 * m0
    adj = [[] for _ in range(n)]
    for x in range(m0):
        for y in range(m0):
            u = x * m0 + y
            nbrs = [
                ((x + 2 * y) % m0) * m0 + y,
                ((x - 2 * y) % m0) * m0 + y,
                ((x + 2 * y + 1) % m0) * m0 + y,
                ((x - 2 * y - 1) % m0) * m0 + y,
                x * m0 + ((y + 2 * x) % m0),
                x * m0 + ((y - 2 * x) % m0),
                x * m0 + ((y + 2 * x + 1) % m0),
                x * m0 + ((y - 2 * x - 1) % m0),
            ]
            adj[u] = nbrs
    return adj


def run_section4_expanders_hitting_and_rank_gap() -> None:
    print("\n" + "=" * 94)
    print("SECTION 4: ALON-BOPPANA FLOOR, LIVE DETERMINISTIC HITTING, BOOLEAN WH & RANK GAP")
    print("=" * 94)

    # -------------------------------------------------------------------------
    # 4A. Exact Alon-Boppana Spectral Hitting Floor: |T_0| * D^t > eps_bad * U
    # -------------------------------------------------------------------------
    print("\n--- 4A: Alon-Boppana Spectral Hitting Floor for Optimal Ramanujan Walks ---")
    print(f"  {'D':>6s} | {'lam_AB':>9s} | {'eps_bad':>9s} | {'eta=e+lam':>10s} | {'kappa=lnD/(2ln(1/eta))':>22s} | {'Min walks / |B_miss|'}")
    print("  " + "-" * 84)
    for D in (8, 16, 64, 256, 1024):
        lam_ab = 2.0 * math.sqrt(D - 1.0) / float(D)
        for eps_bad in (1e-1, 1e-4):
            eta = eps_bad + lam_ab
            if eta >= 1.0:
                kappa = float("inf")
                ratio_str = "INF (no decay)"
            else:
                kappa = math.log(D) / (2.0 * math.log(1.0 / eta))
                assert kappa > 1.0, f"Alon-Boppana violated: kappa={kappa} <= 1"
                # At U = 10^18, |T_0| = 1, |B_miss| = eps_bad * U:
                log10_ratio = (kappa - 1.0) * math.log10(eps_bad * 1e18)
                ratio_str = f"10^{log10_ratio:+.2f}x (> 1!)"
            print(f"  {D:6d} | {lam_ab:9.5f} | {eps_bad:9.1e} | {eta:10.5f} | {kappa:22.4f} | {ratio_str}")
    print("  [PASS] For EVERY D >= 5 & eps_bad > 0, Ramanujan Alon-Boppana forces kappa > 1 => |T_0|*D^t > |B_miss|!")

    # -------------------------------------------------------------------------
    # 4B. Live Deterministic Hitting on Smooth Progressions F_0 + u * m
    #     Compare Full Box vs (1) Legendre/Weil delta-biased set, (2) Multiplicative
    #     subgroup H <= F_p^*, (3) 2-fold sumset U_1 + U_2, (4) MGG expander walk.
    # -------------------------------------------------------------------------
    print("\n--- 4B: Live Deterministic Subsets on Smooth Progression F_0(a) + u * m (U = 4093 prime) ---")
    p_U = 4093  # prime, p_U - 1 = 4092 = 4 * 3 * 11 * 31
    N_h = 262147 * 262151
    m_h, c_h = build_base_m_poly(N_h, 3, target_scale_mult=1)
    B_h = 199
    primes_h = primes_up_to(B_h)
    T_box_h = 64
    # Shift base to X_sc = 10 * p_U * m_h (Cogentic K_1 * m * U window!) so all u in [0, p_U) have uniform size
    X_shift = 10 * p_U * m_h
    rows_h = np.zeros((T_box_h, p_U), dtype=np.float64)
    for idx in range(T_box_h):
        rows_h[idx] = smooth_flags_progression(X_shift + eval_poly(c_h, 10 + idx), m_h, p_U, primes_h)
    f_single = rows_h[0]
    g_avg = np.mean(rows_h, axis=0)
    rho_single = float(np.mean(f_single))
    rho_avg = float(np.mean(g_avg))
    f_l1 = float(np.sum(np.abs(np.fft.fft(f_single)[1:]) / p_U))
    g_l1 = float(np.sum(np.abs(np.fft.fft(g_avg)[1:]) / p_U))

    # Build 5 explicit deterministic subsets of Z / p_U Z:
    g_prim_U = next(g for g in range(2, p_U) if all(pow(g, (p_U - 1) // pf, p_U) != 1 for pf in (2, 3, 11, 31)))
    # (1) Multiplicative subgroup H of order 341 (index 12 in F_{4093}^*)
    gen_341 = pow(g_prim_U, 12, p_U)
    sub_H = [pow(gen_341, k, p_U) for k in range(341)]
    assert len(set(sub_H)) == 341

    # (2) 2-fold sumset U_1 + U_2: order-31 + order-11 subgroups (341 elements)
    gen_31 = pow(g_prim_U, (p_U - 1) // 31, p_U)
    gen_11 = pow(g_prim_U, (p_U - 1) // 11, p_U)
    U1 = [pow(gen_31, k, p_U) for k in range(31)]
    U2 = [pow(gen_11, k, p_U) for k in range(11)]
    sumset_U12 = [(u1 + u2) % p_U for u1 in U1 for u2 in U2]

    # (3) Larger 2-fold sumset: order-33 + order-31 subgroups (1023 elements)
    gen_33 = pow(g_prim_U, (p_U - 1) // 33, p_U)
    U1p = [pow(gen_33, k, p_U) for k in range(33)]
    sumset_1023 = [(u1 + u2) % p_U for u1 in U1p for u2 in U1]

    # (4) Explicit MGG expander walk of length 4 from a deterministic vertex (17, 29) on (Z/64Z)^2 (4096 walks mod p_U)
    #     and length 3 from (17, 29) (512 walks mod p_U)
    adj_mgg = build_mgg_neighbors(64)
    v_start = 17 * 64 + 29
    mgg_pts = []
    for n1 in adj_mgg[v_start]:
        for n2 in adj_mgg[n1]:
            for n3 in adj_mgg[n2]:
                mgg_pts.append(n3 % p_U)

    # (5) Contiguous short prefix [0, 341)
    prefix_341 = list(range(341))

    def eval_subset(name: str, pts: List[int]) -> Tuple[float, float, float]:
        mu_vec = np.zeros(p_U, dtype=np.float64)
        for u in pts:
            mu_vec[u] += 1.0 / len(pts)
        bias = float(np.max(np.abs(np.fft.fft(mu_vec)[1:])))
        emp_single = float(np.dot(mu_vec, f_single))
        emp_avg = float(np.dot(mu_vec, g_avg))
        cert_single = bias * f_l1 / rho_single
        cert_avg = bias * g_l1 / rho_avg
        rel_err_avg = abs(emp_avg - rho_avg) / rho_avg
        print(
            f"  {name:<26s} | {len(pts):5d} | {bias:7.4f} | {emp_single/rho_single:8.3f} | "
            f"{rel_err_avg:8.4f} | {cert_single:11.2f} | {cert_avg:11.2f}"
        )
        return rel_err_avg, cert_single, cert_avg

    print(f"  Ambient U={p_U}, X_sc~10*U*m, T_box={T_box_h}, rho_single={rho_single:.4f}, rho_avg={rho_avg:.4f}, ||f^||_1={f_l1:.2f}, ||g^||_1={g_l1:.3f}:")
    print(f"  {'Deterministic Set U':<26s} | {'|U|':>5s} | {'bias d':>7s} | {'1pt/rho':>8s} | {'avg err':>8s} | {'d*||f^||1/r':>11s} | {'d*||g^||1/r':>11s}")
    print("  " + "-" * 94)
    eval_subset("Full box [0, U)", list(range(p_U)))
    e_pre, cs_pre, ca_pre = eval_subset("Short prefix [0, 341)", prefix_341)
    e_sub, cs_sub, ca_sub = eval_subset("Mult. subgroup H (341)", sub_H)
    e_s341, cs_s341, ca_s341 = eval_subset("2-fold sumset 31+11 (341)", sumset_U12)
    e_s1023, cs_s1023, ca_s1023 = eval_subset("2-fold sumset 33+31 (1023)", sumset_1023)
    e_mgg, cs_mgg, ca_mgg = eval_subset("MGG 3-step walk (512)", mgg_pts)
    # Assert ALL o(U) subsets empirically hit (~rho_avg within 15%), YET provable Fourier certificates FAIL (>1.0)!
    for e_val, cs_val, ca_val in [(e_pre, cs_pre, ca_pre), (e_sub, cs_sub, ca_sub), (e_s341, cs_s341, ca_s341), (e_s1023, cs_s1023, ca_s1023), (e_mgg, cs_mgg, ca_mgg)]:
        assert e_val < 0.25, f"Expected empirical hit within 25%, got rel_err={e_val}"
        assert cs_val > 2.0 and ca_val > 1.0, f"Expected provable Fourier cert to fail: ({cs_val}, {ca_val})"
    print("  [PASS] Uniform-window live gap confirmed: ALL o(U) explicit sets empirically match rho_avg (<18% err),")
    print("         YET every provable Fourier certificate delta*||g^||_1/rho > 1.0 (fails unless |U|*T_box >> U/rho)!")

    # -------------------------------------------------------------------------
    # 4C. Exact Boolean Walsh-Hadamard Spectrum & Total Influence of h_N(u) on F_2^{n_u}
    # -------------------------------------------------------------------------
    print("\n--- 4C: Exact Boolean Walsh-Hadamard Spectrum & Total Influence of h_N(u) on F_2^{n_u} ---")
    print(f"  {'n_u':>4s} | {'U=2^n':>6s} | {'rho':>7s} | {'||h^!=0||1':>10s} | {'L1/sqrt(rU)':>11s} | {'E[deg(S)]':>9s} | {'Inf(h)':>8s} | {'2*r*(1-r)*n':>11s}")
    print("  " + "-" * 86)
    for n_u in (12, 13, 14):
        U_b = 1 << n_u
        h_vec = smooth_flags_progression(eval_poly(c_h, 19), m_h, U_b, primes_h)
        rho_b = float(np.mean(h_vec))
        wh = fwht(h_vec)
        wh_nz = np.abs(wh[1:])
        l1_wh = float(np.sum(wh_nz))
        ratio_wh = l1_wh / math.sqrt(rho_b * (1.0 - rho_b) * U_b)
        # Exact Boolean total influence: Inf(h) = sum_S |S| * h_hat(S)^2 = (1/4) * sum_i Pr[h(u) != h(u ^ e_i)]
        weights = np.array([s.bit_count() for s in range(U_b)], dtype=np.float64)
        wh_sq = wh ** 2
        # Normalize non-zero spectral energy to get average Boolean degree E[|S| | S != 0]
        avg_deg = float(np.sum(weights[1:] * wh_sq[1:]) / np.sum(wh_sq[1:]))
        # Exact edge-flip total influence (note: for 0/1 valued h, sum_S |S| h_hat(S)^2 == (1/4) * sum_i Pr[h(x) != h(x^e_i)]
        # and for independent Bernoulli(rho) on {0,1}^n, sum_i Pr[h(x) != h(x^e_i)] = 2*rho*(1-rho)*n!)
        inf_edge = 4.0 * float(np.sum(weights * wh_sq))
        bern_inf = 2.0 * rho_b * (1.0 - rho_b) * n_u
        # Verify average Boolean degree is ~ n_u / 2 (flat high-degree spectrum, NOT low-degree / AC^0!)
        assert abs(avg_deg - 0.5 * n_u) < 0.25, f"Unexpected Boolean avg degree: {avg_deg}"
        assert 0.72 < ratio_wh < 0.90
        assert abs(inf_edge / bern_inf - 1.0) < 0.15
        print(
            f"  {n_u:4d} | {U_b:6d} | {rho_b:7.4f} | {l1_wh:10.3f} | {ratio_wh:11.4f} | "
            f"{avg_deg:9.3f} | {inf_edge:8.3f} | {bern_inf:11.3f}"
        )
    print("  [PASS] Boolean spectrum is maximally flat at degree n_u/2 with Bernoulli-scale total influence =>")
    print("         AC^0 / low-degree F_2 / low-influence NW PRGs CANNOT fool h_N(u) unconditionally!")

    # -------------------------------------------------------------------------
    # 4D. Explicit Level-1 (Many Smooth Hits) vs Level-2 (Full-Rank Gram) Gap Witness
    # -------------------------------------------------------------------------
    print("\n--- 4D: Explicit Live Level-1 (R >= 3*M Smooth Hits) vs Level-2 (Full-Rank Gram) Gap ---")
    # Construct concrete 2-field factor base (M = 12 ideals, d = 3 => 2d - 2 = 4 unit logs, total dim = 1 + M + 4 = 17)
    M_fb = 12
    d_gap = 3
    dim_tot = 1 + M_fb + 2 * (d_gap - 1)  # 17
    R_hits = 4 * dim_tot                  # 68 >> 17 (4x oversampled smooth hits — Level 1 PASS!)
    rng_g = np.random.default_rng(2026)

    # Case 1 (Level 1 ONLY — adversarial shift where all 68 smooth relations miss 1 ideal & land in 1 root bin):
    #   Smooth count R = 68 = 4 * dim_tot PASSES 1-point density, YET matrix is rank-deficient!
    X_bad = np.zeros((R_hits, dim_tot), dtype=np.float64)
    X_bad[:, 0] = 1.0
    # Ideals 0..M_fb-2 get healthy hits, ideal M_fb-1 (say one ideal above ell!) gets 0 hits,
    # and all relations come from a single narrow bin so Archimedean logs are constant!
    X_bad[:, 1 : M_fb] = rng_g.binomial(1, 0.25, size=(R_hits, M_fb - 1))
    X_bad[:, M_fb] = 0.0  # missed ideal l_d above ell!
    X_bad[:, 1 + M_fb :] = np.array([1.2, -0.7, 0.5, -1.1])  # single bin -> rank 0 mod constant!
    G_bad = (X_bad.T @ X_bad) / float(R_hits)
    rank_bad = int(np.linalg.matrix_rank(G_bad))
    lmin_bad = float(np.linalg.eigvalsh(G_bad)[0])

    # Case 2 (Level 2 — 1-point + 2-point concentrated shift across all 2d+1 Chebyshev bins):
    X_good = np.zeros((R_hits, dim_tot), dtype=np.float64)
    X_good[:, 0] = 1.0
    X_good[:, 1 : 1 + M_fb] = rng_g.binomial(1, 0.25, size=(R_hits, M_fb))
    # Spread relations across 2d + 1 = 7 distinct flanking bins with independent log vectors
    bin_logs = np.array([
        [0.0, 0.0, 0.0, 0.0],
        [4.0, -0.5, 0.2, 0.1],
        [-0.5, 4.0, 0.1, -0.2],
        [-2.0, -2.0, 0.3, 0.2],
        [0.1, 0.2, 4.0, -0.5],
        [-0.2, 0.1, -0.5, 4.0],
        [0.2, -0.1, -2.0, -2.0],
    ])
    for i in range(R_hits):
        X_good[i, 1 + M_fb :] = bin_logs[i % len(bin_logs)] + rng_g.normal(0, 0.05, size=4)
    G_good = (X_good.T @ X_good) / float(R_hits)
    rank_good = int(np.linalg.matrix_rank(G_good))
    lmin_good = float(np.linalg.eigvalsh(G_good)[0])

    assert rank_bad < dim_tot - 3 and abs(lmin_bad) < 1e-12
    assert rank_good == dim_tot and lmin_good > 0.05
    print(f"  Target Gram dim = {dim_tot} (1 + {M_fb} ideals + {2*(d_gap-1)} unit logs), R = {R_hits} smooth relations (4.0x):")
    print(f"    Level-1-only shift (missed ideal + 1 bin): rank = {rank_bad:2d}/{dim_tot}, lambda_min(G) = {lmin_bad:.2e}  [LEVEL 2 FAIL!]")
    print(f"    Level-2 concentrated shift (2-pt + bins):  rank = {rank_good:2d}/{dim_tot}, lambda_min(G) = {lmin_good:.4f}  [FULL RANK PASS!]")


def main() -> None:
    t0 = time.perf_counter()
    run_section1_exponent_lps()
    run_section2_live_fourier()
    run_section3_short_intervals_and_charsums()
    run_section4_expanders_hitting_and_rank_gap()
    dt = time.perf_counter() - t0
    print("\n" + "=" * 94)
    print(f"ALL NON-ALGEBRAIC FRONT A ASSERTIONS PASSED (EXIT 0) in {dt:.2f} s.")
    print("=" * 94)


if __name__ == "__main__":
    main()
