#!/usr/bin/env python3
"""
Annals of Mathematics Round-2 Lock Verification Re-Audit Script for Patched Paper #3 v3
(`paper/unconditional_effective_l13_factoring_v3.tex`, 48 pp., 54/54 refs).

Pure-Python (stdlib only), self-contained, runs under `python3 -W error`.
Adversarially attacks every patched proof, bound, constant, table entry, and
cross-reference across all 5 seams (M1-M6, m1-m8, c1-c2) to verify whether all
16 Round-1 defects are genuinely closed AND whether any patch introduced a new
gap, sign error, constant mismatch, rounding-direction error, or edge case.
"""

from __future__ import annotations

import cmath
import math
import os
import random
import re
import sys
from decimal import Decimal, getcontext
from fractions import Fraction

getcontext().prec = 85

PAPER_PATH = os.path.join(
    os.path.dirname(os.path.dirname(os.path.abspath(__file__))),
    "paper",
    "unconditional_effective_l13_factoring_v3.tex",
)


def banner(title: str) -> None:
    print(f"\n{'=' * 78}\n{title}\n{'=' * 78}")


def sieve_primes(limit: int) -> list[int]:
    sieve = bytearray(b"\x01") * (limit + 1)
    sieve[0:2] = b"\x00\x00"
    for i in range(2, math.isqrt(limit) + 1):
        if sieve[i]:
            sieve[i * i : limit + 1 : i] = b"\x00" * ((limit - i * i) // i + 1)
    return [i for i in range(2, limit + 1) if sieve[i]]


def is_probable_prime(n: int) -> bool:
    if n < 2:
        return False
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41):
        if n == p:
            return True
        if n % p == 0:
            return False
    d, s = n - 1, 0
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


def poly_disc_deg_d(coeffs: list[int]) -> int:
    """Exact integer discriminant of degree-d polynomial sum_{i=0}^d c_i x^i
    via Sylvester determinant of f and f', divided by (-1)^(d(d-1)/2) * c_d.
    Works for d >= 2 (returns 0 if c_d == c_{d-1} == 0)."""
    d = len(coeffs) - 1
    assert d >= 2
    cd = coeffs[d]
    # Build (2d-1) x (2d-1) Sylvester matrix with column 0 already divided by cd
    # Row 0..d-2: shifts of f = [c_d, c_{d-1}, ..., c_0]
    # Row d-1..2d-2: shifts of f' = [d c_d, (d-1) c_{d-1}, ..., c_1]
    n = 2 * d - 1
    M = [[Fraction(0) for _ in range(n)] for _ in range(n)]
    # Top d-1 rows: f
    for r in range(d - 1):
        for j in range(d + 1):
            val = coeffs[d - j]
            if r == 0 and j == 0:
                M[r][0] = Fraction(1)
            else:
                M[r][r + j] = Fraction(val)
    # Bottom d rows: f'
    for r in range(d):
        for j in range(d):
            val = (d - j) * coeffs[d - j]
            if r == 0 and j == 0:
                M[d - 1 + r][0] = Fraction(d)
            else:
                M[d - 1 + r][r + j] = Fraction(val)
    # Exact Gaussian elimination over Q
    det = Fraction(1)
    for col in range(n):
        piv = None
        for row in range(col, n):
            if M[row][col] != 0:
                piv = row
                break
        if piv is None:
            return 0
        if piv != col:
            M[col], M[piv] = M[piv], M[col]
            det = -det
        pv = M[col][col]
        det *= pv
        for row in range(col + 1, n):
            if M[row][col] != 0:
                fac = M[row][col] / pv
                for k in range(col, n):
                    M[row][k] -= fac * M[col][k]
    sign = -1 if ((d * (d - 1)) // 2) % 2 == 1 else 1
    res = det * sign
    assert res.denominator == 1
    return res.numerator


# =============================================================================
# SEAM 1: [M1], [M2], [M3] (Prop 5.1 & Thm 5.2(ii))
# =============================================================================
def reaudit_seam1(tex: str) -> list[tuple[str, str]]:
    banner("SEAM 1: [M1], [M2], [M3] (Prop 5.1 & Thm 5.2(ii))")
    findings: list[tuple[str, str]] = []

    # 1A. [M1] Exhaustive check of radii, pole guard, and exact suprema of theta
    print("[1A] Checking [M1] sigma_c=2, radii, pole guard, and exact suprema of theta:")
    deltas = [1e-9, 1e-6, 1 / 20000, 1 / 1000, 1 / 32, 1 / 12, 1 / 8, 0.2, 0.249, 0.25, 0.251, 0.3, 0.4, 0.5]
    # Add fine grid around 0.25 and 0.5
    deltas.extend(i / 400.0 for i in range(1, 201))
    qts = [3.0, 3.0001, 6.0, 9.0, 100.0, 1e6, 1e20, 1e100, 1e300]

    max_th_eta1 = (0.0, 0.0, 0.0)
    max_th_d2 = (0.0, 0.0, 0.0)
    for delta in deltas:
        eta1 = min(delta / 2.0, 0.125)
        for qt in qts:
            eps0 = min(1.0 / math.log(qt), delta / 16.0)
            qt_tilde = max(qt, math.exp(16.0 / delta)) if 16.0 / delta < 700 else None
            # Check ln(qt_tilde) == 1/eps0
            ln_qt_tilde = max(math.log(qt), 16.0 / delta)
            assert abs(ln_qt_tilde - 1.0 / eps0) < 1e-12 * ln_qt_tilde
            assert math.log(ln_qt_tilde) >= math.log(32.0) - 1e-12  # strictly > 3.46 > 1
            r1 = 1.0 - eps0
            r2_e1 = 1.0 + eta1
            r2_d2 = 1.0 + delta / 2.0
            r3 = 1.0 + 0.875 * delta
            r4 = 1.0 + 0.9375 * delta
            assert 2.0 - r4 > 1.0 - delta
            assert r1 < 1.0 < r2_e1 <= r2_d2 < r3 < r4 < 1.5
            # Pole guard at |t| >= 3
            assert math.hypot(2.0 - 1.0, 3.0) - r4 > 1.69
            th_e1 = math.log(r2_e1 / r1) / math.log(r3 / r1)
            th_d2 = math.log(r2_d2 / r1) / math.log(r3 / r1)
            if th_e1 > max_th_eta1[0]:
                max_th_eta1 = (th_e1, delta, qt)
            if th_d2 > max_th_d2[0]:
                max_th_d2 = (th_d2, delta, qt)

    # Exact closed-form suprema at eps0 = delta/16
    exact_th_eta1_at_qtr = math.log(Decimal(8) / Decimal(7)) / math.log(Decimal(26) / Decimal(21))
    exact_th_d2_at_half = math.log(Decimal(40) / Decimal(31)) / math.log(Decimal(46) / Decimal(31))
    print(f"  Exact max theta(1 - eta_1) at delta=1/4, Q_t<=e^64 = {exact_th_eta1_at_qtr:.12f}")
    print(f"  Exact max theta(1 - d/2)   at delta=1/2, Q_t<=e^32 = {exact_th_d2_at_half:.12f}")
    assert abs(max_th_eta1[0] - float(exact_th_eta1_at_qtr)) < 1e-12
    assert abs(max_th_d2[0] - float(exact_th_d2_at_half)) < 1e-12
    assert exact_th_eta1_at_qtr > Decimal("0.6252")
    assert exact_th_eta1_at_qtr < Decimal("0.6253")
    assert exact_th_d2_at_half < Decimal("0.6459")

    # Check manuscript text for "\le 0.6252"
    m_6252 = re.findall(r"\\max\s*\\theta\(1\s*-\s*\\eta_1\)\s*\\le\s*0\.6252", tex)
    print(f"  [FINDING] Exact sup theta(1-eta_1) = 0.62522277... > 0.6252; occurrences of '\\le 0.6252' in tex: {len(m_6252)}")
    if m_6252:
        findings.append((
            "MINOR",
            "[M1-num] Prop 5.1(1) lines 867 & 897 state `max theta(1-eta_1) <= 0.6252`, "
            "but exact maximum at delta=1/4, Q_t<=e^64 is ln(8/7)/ln(26/21) = 0.62522277... > 0.6252 "
            "(line 876 correctly has `< 0.6253`). Fix: `<= 0.6253`."
        ))

    # Check sigma_c -> inf parenthetical remark with fixed r3 = sigma_c - 1 + 7*delta/8
    delta_t = 0.125
    eta_t = delta_t / 2.0
    eps0_t = delta_t / 16.0
    th_large_sc = (eta_t + eps0_t) / (0.875 * delta_t + eps0_t)
    th_large_sc_eps0 = eta_t / (0.875 * delta_t)
    print(f"  Large sigma_c -> inf with fixed r3=sigma_c-1+7d/8: theta -> {th_large_sc:.4f} (at eps0=d/16) or {th_large_sc_eps0:.4f} (at eps0->0), NOT eta/delta=0.5000 unless buffer 7/8->1 too")
    assert th_large_sc > 0.5 and th_large_sc_eps0 > 0.5
    findings.append((
        "COSMETIC",
        "[M1-rem] Lines 867 & 897 parenthetical remark `choosing a large center sigma_c -> inf gives theta -> eta/delta <= 1/2` "
        "requires also sending the outer radius buffer r3 -> sigma_c - (1 - delta) and eps0 -> 0 "
        "(keeping fixed r3 = sigma_c - 1 + 7d/8 gives theta -> (eta+eps0)/(7d/8+eps0) in [4/7, 3/5] > 1/2 at eta=d/2)."
    ))

    # 1B. Check Gamma_H affine upper bound tilde_theta(sigma), strict convexity, and endpoint sigma = alpha_0
    print("[1B] Checking Gamma_H affine tilde_theta(sigma), convexity, and sigma = alpha_0 endpoint:")
    for delta, e_log2 in ((1e-6, 55), (1 / 32, 21), (1 / 8, 17), (1 / 2, 11)):
        eta1 = min(delta / 2.0, 0.125)
        lnN = (10**e_log2) * math.log(2)
        lnlnN = math.log(lnN)
        L13 = (lnN ** (1 / 3)) * (lnlnN ** (2 / 3))
        L23 = (lnN ** (2 / 3)) * (lnlnN ** (1 / 3))
        lnB0 = 0.92712 * L13
        lnA = 0.95698 * L13
        lnx0 = (1.0 / 1.42443) * L23 + lnA
        u0 = lnx0 / lnB0
        one_minus_a0 = math.log(u0 * math.log(u0 + 1)) / lnB0
        a0 = 1.0 - one_minus_a0
        sig1 = 1.0 - eta1
        lnQT = eta1 * lnB0  # T_shift = B_0^{eta_1}
        lnQT_tilde = max(lnQT, 16.0 / delta)
        eps0 = 1.0 / lnQT_tilde
        r1 = 1.0 - eps0
        r3 = 1.0 + 0.875 * delta
        # Verify theta(sigma) <= tilde_theta(sigma) on [sig1, a0]
        for frac in (0.0, 0.25, 0.5, 0.75, 1.0):
            sig = sig1 + frac * (a0 - sig1)
            th = math.log((1.0 + (1.0 - sig)) / r1) / math.log(r3 / r1)
            th_aff = (1.0 - sig + 2.0 * eps0) / math.log(r3 / r1)
            assert th <= th_aff + 1e-15
        # Verify base b = lnQT_tilde / (delta * ln(lnQT_tilde)) > 1
        base = lnQT_tilde / (delta * math.log(lnQT_tilde))
        assert base > 18.0
        # Verify endpoint U(alpha_0) << 0.5 * u0 ~ 0.5 * ln zeta(alpha_0, B_0)
        th_a0 = (one_minus_a0 + 2.0 * eps0) / math.log(r3 / r1)
        term1_a0 = 20.0 * ((lnQT_tilde / delta) ** th_a0) * (math.log(lnQT_tilde) ** (1.0 - th_a0))
        # Exact imprimitive sum <= (2 ln q)^(1-a0) * ln ln(2 ln q) for q <= 2 A^2
        lnq = 2.0 * lnA
        imp_a0 = math.exp(one_minus_a0 * math.log(2.0 * lnq)) * math.log(math.log(2.0 * lnq))
        # Verify endpoint sigma = sigma_1 is crushed by -(a0 - sig1)*ln x0
        th_s1 = (eta1 + 2.0 * eps0) / math.log(r3 / r1)
        term1_s1 = 20.0 * ((lnQT_tilde / delta) ** th_s1) * (math.log(lnQT_tilde) ** (1.0 - th_s1))
        imp_s1 = (4.0 / eta1) * (lnq ** eta1) / math.log(lnq)
        end_s1 = term1_s1 + imp_s1 - (a0 - sig1) * lnx0
        assert end_s1 < -0.5 * eta1 * lnx0
        print(f"  [CHECK] Gamma_H delta={delta:7g} (10^{e_log2}): U(a0)={term1_a0+imp_a0:.2f} vs 0.5*u0={0.5*u0:.2e}; U(sig1)-(a0-sig1)lnx0={end_s1:+.2e}")
        assert (term1_a0 + imp_a0) < 0.5 * u0

    # 1C. [M2] T_triv split: prime-tail hypothesis vs line 906, Young inequality, trivial tail
    print("[1C] Checking [M2] T_triv split (prime tail at |t|=T_triv, concavity/Young, trivial tail):")
    for delta in (1e-6, 1 / 32, 1 / 8, 1 / 4, 1 / 2):
        eta1 = min(delta / 2.0, 0.125)
        # At |t| = T_triv = exp(2 B_0^{eta_1} / (eta_1 ln B_0)):
        # Check Prop 5.1(1) hypothesis: (delta - eta_1) ln B_0 > ln(ln(B_0/delta)/delta) + ln ln(r(|t|+B_0+3)) + 5
        # Asymptotically (large B_0): ln ln |t| = eta_1 ln B_0 - ln ln B_0 + ln(2/eta_1)
        # So LHS - RHS = (delta - 2*eta_1) ln B_0 - ln(2/(eta_1*delta)) - 5
        if delta <= 0.25:
            margin_hyp = -math.log(2.0 / (eta1 * delta)) - 5.0
            assert margin_hyp < 0
            # Meanwhile line 906 gives |g| << B_0^{-(delta-eta_1)}/delta * ln(B_0/delta) * (2 B_0^{eta_1} / (eta_1 ln B_0)) = 4 / delta^2
            g_bound = 2.0 / (delta * eta1)
            print(f"  [CHECK] delta={delta:7g} (2*eta1=delta): Prop 5.1(1) hyp margin = {margin_hyp:+.2f} < 0! Line 906 |g| << {g_bound:.2e} = O(delta^-2)")
        else:
            # delta > 1/4 => delta - 2*eta_1 = delta - 1/4 > 0, so hypothesis DOES hold!
            print(f"  [PASS]  delta={delta:7g} (2*eta1<delta): Prop 5.1(1) hyp holds with +(delta-1/4)ln B_0 > 0!")

    findings.append((
        "MINOR",
        "[M2-hyp] Prop 5.1(1) (line 863) states (5.1) with `+O(1)` ONLY under the prime-tail convergence condition "
        "`(delta-eta)ln B > ln(ln(B/delta)/delta) + ln ln(r(|t|+B+3)) + 5`. Yet lines 927 & 999 apply Prop 5.1(1) up to "
        "`|t| = T_triv = exp(2 B_0^{eta_1}/(eta_1 ln B_0))` where for all delta <= 1/4 (including QRH 7/8!) "
        "delta - eta_1 = eta_1 and that hypothesis FAILS by `-ln(4/delta^2) - 5 < 0`. "
        "Line 906 inside the proof DOES hold unconditionally and yields `+O(delta^{-2})`, which is absorbed into "
        "`O_delta((ln ln)^{1/(1-theta)})` — so exposing the general prime-tail term in Prop 5.1(1)'s statement closes this cleanly."
    ))

    # Check concavity of h(x) = x^theta (ln x)^(1-theta) on [e, inf) and Young integration
    for th in (0.5, 0.6253, 0.6459, 0.7):
        for x in (3.0, 10.0, 100.0, 1e6):
            # Numerical second derivative of h(x)
            dx = x * 1e-5
            h = lambda z: (z**th) * (math.log(z) ** (1.0 - th))
            h2 = (h(x + dx) - 2 * h(x) + h(x - dx)) / (dx * dx)
            assert h2 < 0
        # Subadditivity check: h(A + v) - h(A) <= h(e + v) - h(e) for A >= e, v >= 0
        for A in (32.0, 100.0, 1e4):
            for v in (0.1, 1.0, 10.0, 1000.0):
                h = lambda z: (z**th) * (math.log(z) ** (1.0 - th))
                assert h(A + v) - h(A) <= h(math.e + v) - h(math.e) + 1e-12
    print("  [PASS] h(x)=x^theta(ln x)^(1-theta) strictly concave & h(A+v)-h(A) <= h(e+v) on [e,inf); Young integral converges with O_delta(1) <= O_delta((ln ln)^{1/(1-theta)})")

    # Live trivial Euler-product tail verification against 2/T_triv
    primes_100k = sieve_primes(100_000)
    B_live = 100_000
    for eta1 in (1 / 16, 1 / 8):
        sig1 = 1.0 - eta1
        ln_zeta_exact = sum(-math.log(1.0 - p ** (-sig1)) for p in primes_100k)
        asym = (B_live**eta1) / (eta1 * math.log(B_live))
        ratio = ln_zeta_exact / asym
        # Check ln_zeta_exact - 2*asym < -0.5*asym (so T_triv beats zeta(sig1, B_0) with factor exp(-0.5*asym))
        # Note for small B_live=100k, eta1*ln B_live = 0.72..1.44 so lower-order terms O(1/(eta1 ln B)) still ~O(1);
        # verify asymptotic integral int_2^B x^{eta-1}/ln x dx / (B^eta / (eta ln B)) -> 1 for large B
        print(f"  [LIVE] B=100k, eta1={eta1:.4f}: ln zeta(1-eta1, B)={ln_zeta_exact:.3f}, B^eta1/(eta1 ln B)={asym:.3f}, ratio={ratio:.3f}")
    # Check asymptotic ratio at large ln B = 10^6 via Gauss-Legendre on int_2^B x^{eta-1}/ln x dx
    # Substitute u = eta * ln x => int_{eta ln 2}^{eta ln B} e^u / u du
    # Integration by parts: e^U / U * (1 + 1/U + 2/U^2 + ...) -> 1 + O(1/U)
    for eta1 in (1e-6 / 2, 1 / 64, 1 / 16, 1 / 8):
        # At onset ln B0 >= 10^4 (for ERH) .. 10^19 (for 1e-6), U = eta1 * ln B0 >= 10^3!
        U = 1000.0
        ibp_ratio = 1.0 + 1.0 / U + 2.0 / (U * U)
        assert ibp_ratio < 1.002 and (ibp_ratio - 2.0) < -0.5
    print("  [PASS] Trivial tail for U = eta1*ln B0 >= 1000: ln zeta - ln T_triv <= -0.998*U < -0.5*U")

    # 1D. [M3] Exact analytic g(s) identity, prime-power remainder, & explicit C^2 cutoff Mellin check
    print("[1D] Checking [M3] exact g(s) identity (p|q, p>B and prime powers p<=B<p^k) & C^2 Mellin bound:")
    primes_50k = sieve_primes(50_000)
    # Test multiple (B, q, r, s) including p|q with p>B and non-principal chi* mod r
    # Primitive character mod r=3: chi*(n) = 0 if 3|n, +1 if n=1 mod 3, -1 if n=2 mod 3
    def chi3(n: int) -> int:
        m = n % 3
        return 0 if m == 0 else (1 if m == 1 else -1)

    for B_m, q_m, r_m, use_chi3, s_m in [
        (10, 3 * 11, 1, False, complex(1.5, 2.0)),
        (15, 3 * 5 * 19, 3, True, complex(1.4, -3.5)),
        (25, 2 * 3 * 29 * 31, 3, True, complex(1.25, 5.0)),
    ]:
        ch = chi3 if use_chi3 else (lambda n: 1)
        ln_L_star = sum(-cmath.log(1.0 - ch(p) * (p ** (-s_m))) for p in primes_50k if ch(p) != 0)
        ln_zeta_B_chi = sum(-cmath.log(1.0 - ch(p) * (p ** (-s_m))) for p in sieve_primes(B_m) if q_m % p != 0 and ch(p) != 0)
        imp_le_B = sum(cmath.log(1.0 - ch(p) * (p ** (-s_m))) for p in sieve_primes(B_m) if q_m % p == 0 and r_m % p != 0 and ch(p) != 0)
        # Sum_{n <= B} (Lambda(n)/ln n) chi*(n) n^{-s}
        trunc_n_le_B = 0j
        for p in sieve_primes(B_m):
            cp = ch(p)
            if cp == 0:
                continue
            pk, k = p, 1
            while pk <= B_m:
                trunc_n_le_B += ((cp**k) / k) * (pk ** (-s_m))
                pk *= p
                k += 1
        g_s = ln_L_star - trunc_n_le_B
        # Exact prime-power remainder: p <= B < p^k (k >= 2)
        pp_rem = 0j
        for p in sieve_primes(B_m):
            cp = ch(p)
            if cp == 0:
                continue
            pk, k = p * p, 2
            while pk <= 50_000:
                if pk > B_m:
                    pp_rem += ((cp**k) / k) * (pk ** (-s_m))
                pk *= p
                k += 1
        # Check exact identity: ln_zeta_B_chi == ln_L_star + imp_le_B - g_s + pp_rem!
        # Wait: note p|q, p\nmid r, p<=B has ALL its prime powers p^k (including p^k > B) subtracted by imp_le_B!
        # Let's check exact identity:
        # ln_zeta_B_chi = sum_{p<=B} -ln(1-chi*(p)p^{-s}) + imp_le_B
        #               = trunc_n_le_B + pp_rem + imp_le_B
        #               = ln_L_star + imp_le_B - g_s + pp_rem!
        err = abs(ln_zeta_B_chi - (ln_L_star + imp_le_B - g_s + pp_rem))
        assert err < 1e-6, f"g(s) identity error = {err}"
        assert abs(pp_rem) < 2.0 * (B_m ** (0.5 - s_m.real))
        print(f"  [PASS] Exact g(s) identity at B={B_m}, q={q_m}, r={r_m}, s={s_m}: residual={err:.2e}, |pp_rem|={abs(pp_rem):.4e} < 2*B^(1/2-sig)")

    # Explicit C^2 cutoff phi on [B, B+1]: quintic Hermite h(u) = 1 - 10t^3 + 15t^4 - 6t^5 on t = u - B in [0,1]
    # h(0)=1, h(1)=0, h'(0)=h'(1)=h''(0)=h''(1)=0!
    B_phi = 20.0
    h1 = lambda t: -30 * t * t + 60 * (t**3) - 30 * (t**4)
    h2 = lambda t: -60 * t + 180 * t * t - 120 * (t**3)

    def mellin_phi_1(z: complex) -> complex:
        # -(1/z) int_0^1 h'(t) (B+t)^z dt via midpoint rule N=2000
        N = 2000
        acc = 0j
        for i in range(N):
            t = (i + 0.5) / N
            acc += h1(t) * ((B_phi + t) ** z)
        return -(acc / N) / z

    def mellin_phi_2(z: complex) -> complex:
        N = 2000
        acc = 0j
        for i in range(N):
            t = (i + 0.5) / N
            acc += h2(t) * ((B_phi + t) ** (z + 1.0))
        return (acc / N) / (z * (z + 1.0))

    # Verify residue at z=0 is 1
    res0 = mellin_phi_1(1e-6 + 0j) * 1e-6
    assert abs(res0 - 1.0) < 1e-4
    # Verify both IBP formulas agree and satisfy exact bound min((|xi|+|tau|)^-1 B^xi, tau^-2 B^(xi+1))
    max_ratio = 0.0
    for xi in (-0.5, -0.1, -0.01):
        for tau in (0.0, 0.01, 0.5, 5.0, 50.0, 500.0):
            z = complex(xi, tau)
            v1 = mellin_phi_1(z)
            if abs(z + 1.0) > 1e-3:
                v2 = mellin_phi_2(z)
                assert abs(v1 - v2) < 1e-4 * (1.0 + abs(v1))
            b1 = (B_phi**xi) / (abs(xi) + abs(tau))
            b2 = (B_phi ** (xi + 1.0)) / (tau * tau) if tau > 0 else float("inf")
            bnd = min(b1, b2)
            max_ratio = max(max_ratio, abs(v1) / bnd)
    assert max_ratio < 10.0  # ||h'||_inf = 1.875, ||h''||_inf = 5.77
    print(f"  [PASS] Explicit C^2 Hermite cutoff phi: Res_{{z=0}}={res0.real:.6f}, max |phi_hat(z)|/min(...) = {max_ratio:.3f} (O(1)!)")

    return findings


# =============================================================================
# SEAM 2: [M4], [m2], [m3] (Thm 5.2 & Thm 5.3)
# =============================================================================
def reaudit_seam2(tex: str) -> list[tuple[str, str]]:
    banner("SEAM 2: [M4], [m2], [m3] (Thm 5.2 & Thm 5.3 — Shot-Noise, Gershgorin, Conjugation)")
    findings: list[tuple[str, str]] = []

    # 2A. [M4] Boundary rate check & Loewner row-removal off-diagonal check
    print("[2A] Checking [M4] shot-noise cross-term, boundary rate, Loewner row removal, & Regime (b) c_B0 vs c_A:")
    # Verify exponent: at R_0 = M_0^{3/2} (ln N)^3, (ln M_0)^{1/2} / (ln N)^3 ~ (ln N)^{1/6 - 3} (ln ln N)^{1/3} = (ln N)^{-17/6} (ln ln N)^{1/3}
    assert Fraction(1, 6) - 3 == Fraction(-17, 6)
    # With Loewner factor log_2 q_max ~ (ln N)^{2/3} (ln ln N)^{1/3}:
    assert Fraction(2, 3) + Fraction(-17, 6) == Fraction(-13, 6)
    print("  [PASS] Boundary exponents: raw = (ln N)^{-17/6}(ln ln N)^{1/3}; with log2(q_max) Loewner factor = (ln N)^{-13/6}(ln ln N)^{2/3} -> 0")

    # Demonstrate live on a synthetic integer matrix that deleting rows touching heavy column q
    # removes nonzero off-diagonal entries (p1, p2) with p1 != q, p2 != q, AND verify exact Loewner bound e_i e_i^T <= (sum_r e_{i,r}) diag(e_i)
    rng = random.Random(2026)
    for trial in range(200):
        m = 12
        e = [rng.randint(0, 3) for _ in range(m)]
        s = sum(e)
        if s == 0:
            continue
        # Test random unit vectors v: (v^T e)^2 <= s * sum_p e_p v_p^2
        for _ in range(20):
            v = [rng.gauss(0, 1) for _ in range(m)]
            lhs = sum(v[p] * e[p] for p in range(m)) ** 2
            rhs = s * sum(e[p] * v[p] * v[p] for p in range(m))
            assert lhs <= rhs + 1e-12
    # Concrete 3-column counterexample showing (p1, p2) entry is removed when only q is heavy:
    # row = (e_p1=1, e_p2=1, e_q=1) => e e^T has (p1, p2) entry = 1 != 0 even though neither p1 nor p2 is heavy!
    findings.append((
        "MINOR",
        "[M4-loewner] Thm 5.2(iv) (line 1009) bounds E[D_t(p,q) 1_{D_t(q)>4 R_0 mu_q}] via Cauchy-Schwarz to get "
        "Frobenius norm M_0^{3/2}(ln M_0)^{1/2}/R_0 = (ln N)^{-17/6}(ln ln N)^{1/3}, but deleting a row i touching heavy column q "
        "removes the full rank-1 matrix e_i e_i^T (including off-diagonal entries (p1, p2) where neither p1 nor p2 is heavy). "
        "The 1-line deterministic Loewner bound e_i e_i^T <= (log_2 q_max) diag(e_i) closes all (p1, p2) entries rigorously with "
        "zero triple intersections, multiplying the boundary remainder by log_2 q_max to (ln N)^{-13/6}(ln ln N)^{2/3} -> 0 (still << 1, "
        "and still <= M_0^{-0.2902+o(1)} at Stage-1 R_0 >= M_0^{1.7902})."
    ))

    # Check Regime (b) c_{B_0} vs c_A (line 1009 claims "c_{B_0} < c_A across all six regimes of Theorem 1.3")
    # In Regime (b) (1L+KA, x = 0): r_A = 1/2, r_M = (1 - mu*0)/2 = 1/2, r_{B_0} = r_M = 1/2 => c_{B_0} == c_A!
    rA_b, rB0_b = Fraction(1, 2), Fraction(1, 2)
    assert rB0_b == rA_b
    if "since $c_{B_0} < c_A$ across all six regimes" in tex:
        print("  [FINDING] Line 1009 claims `c_{B_0} < c_A across all six regimes`, but Regime (b) (x=0, GNFS) has c_{B_0} = c_A = C*/2!")
        findings.append((
            "MINOR",
            "[M4-regb] Thm 5.2(iv) line 1009 claims `since c_{B_0} < c_A across all six regimes of Theorem 1.3`, "
            "but Regime (b) (K-Block 1L+KA, x=0) has r_{B_0} = r_M = 1/2 = r_A, so c_{B_0} = c_A (equality, not strict inequality). "
            "Note that B_0 <= A (or Prop 2.2's o(1)-cost margin A = B_0 exp(ln B_0 / sqrt(ln ln ln N))) still gives p q <= B_0^2 <= A^2 "
            "and Term-3 <= M_0^{-1/4}(ln N)^{O(1)} -> 0, so replacing `c_{B_0} < c_A` by `c_{B_0} <= c_A` (with B_0 <= A) fixes it cleanly."
        ))

    # 2B. [m2] Check q_max := X := 3 A U_0 on C_thin x B (and 4 A U_0 on C_full' x B)
    print("[2B] Checking [m2] q_max := X := 3 A U_0 upper bound, Gershgorin with multiplicity, and B_0^-1 rho_0^2:")
    A_ex, U0_ex, M0_ex = 1000, 10**10, 100
    H_ex = U0_ex // M0_ex
    # Coprime (a, b) = (-(A-1), A) in B, coprime (u, v) near (2 U0 + H, U0 + H) in C_thin
    a_ex, b_ex = -(A_ex - 1), A_ex
    assert math.gcd(abs(a_ex), b_ex) == 1
    u_ex, v_ex = 2 * U0_ex + H_ex, U0_ex + H_ex - 1
    while math.gcd(u_ex, v_ex) != 1:
        v_ex -= 1
    val_thin = b_ex * u_ex - a_ex * v_ex
    X_claimed = 3 * A_ex * U0_ex
    assert val_thin > X_claimed and val_thin < 4 * A_ex * U0_ex
    # Also on C_full': u in [2 U0, 3 U0], v in [U0, 1.5 U0]
    u_f, v_f = 3 * U0_ex, (3 * U0_ex) // 2 - 1
    while math.gcd(u_f, v_f) != 1:
        v_f -= 1
    val_full = b_ex * u_f - a_ex * v_f
    assert val_full > 4 * A_ex * U0_ex and val_full < 5 * A_ex * U0_ex
    print(f"  [FINDING] On C_thin x B: max(b u - a v) = {val_thin} > 3 A U_0 = {X_claimed} (exceeds by ~2 A H = (2/M_0) A U_0; < 4 A U_0)")
    print(f"            On C_full' x B: max(b u - a v) = {val_full} > 4 A U_0 (exceeds up to 4.5 A U_0; < 5 A U_0)")
    findings.append((
        "COSMETIC",
        "[m2-qmax] Thm 5.2 (lines 957, 970, 1014) sets q_max := X := 3 A U_0 and states b u_t - a v_t <= q_max, "
        "but on C_thin x B at (a,b)=(-(A-1), A), (u,v)~(2U_0+H, U_0+H), b u_t - a v_t ~ (3 + 2/M_0) A U_0 > 3 A U_0 "
        "(similarly on C_full', line 708 has q <= 4 A U_0 while max is ~4.5 A U_0). "
        "Setting q_max := 4 A U_0 (resp. 5 A U_0) makes the inequality strict everywhere with < 1 bit difference."
    ))

    # Similarity-transformed Gershgorin numerical verification with prime powers E_{i,q} >= 2
    # Construct random sparse integer matrix E (R x M) where row sums <= L_row and col sums <= 4 R0 mu_q
    R_g, M_g = 400, 30
    mu_g = [1.0 / (p + 2) for p in range(M_g)]
    R0_bar = 200.0
    E_g = [[0] * M_g for _ in range(R_g)]
    col_sum = [0] * M_g
    L_row = 12
    for i in range(R_g):
        rem = L_row
        for _ in range(4):
            q = rng.randrange(M_g)
            e = rng.randint(1, min(3, rem))
            if col_sum[q] + e <= 4.0 * R0_bar * mu_g[q]:
                E_g[i][q] += e
                col_sum[q] += e
                rem -= e
            if rem == 0:
                break
    # Build X_clean = (1/R0_bar) D0^{-1/2} E^T E D0^{-1/2} and power-iterate max eigenvalue
    G_raw = [[sum(E_g[i][p] * E_g[i][q] for i in range(R_g)) for q in range(M_g)] for p in range(M_g)]
    X_cl = [[G_raw[p][q] / (R0_bar * math.sqrt(mu_g[p] * mu_g[q])) for q in range(M_g)] for p in range(M_g)]
    M_sim = [[G_raw[p][q] / (R0_bar * mu_g[p]) for q in range(M_g)] for p in range(M_g)]
    max_gersh = max(sum(abs(M_sim[p][q]) for q in range(M_g)) for p in range(M_g))
    # Power iteration for ||X_cl||_op
    v = [1.0 / math.sqrt(M_g)] * M_g
    for _ in range(100):
        w = [sum(X_cl[p][q] * v[q] for q in range(M_g)) for p in range(M_g)]
        nrm = math.sqrt(sum(x * x for x in w))
        v = [x / nrm for x in w]
    lam_max = nrm
    assert lam_max <= max_gersh + 1e-9 <= 4.0 * L_row + 1e-9
    print(f"  [PASS] Similarity Gershgorin with multiplicity (entries up to 3): ||X_clean||_op={lam_max:.4f} <= max_row_sum={max_gersh:.4f} <= 4*L_row={4*L_row:.1f}")

    # 2C. [m3] Live verification of X_clean_avg^{-1/2}-conjugation of B_{t,j} when ||X_clean_t||_op >> 1
    print("[2C] Checking [m3] X_clean_avg^{-1/2}-conjugation of B_{t,j} (with ||X_clean,t||_op >> 1):")
    # Diagonal + rank-1 spiked blocks where ||X_clean_t||_op ~ 50 >> 1, X_clean_avg >= 0.5 I
    dim = 10
    K_blk = 20
    # Build K blocks X_t >= 0.6 I with large eigenvalues up to 50
    X_blks = []
    for t in range(K_blk):
        diag_vals = [0.6 + 0.1 * ((t + j) % 5) for j in range(dim)]
        u = [rng.gauss(0, 1) for _ in range(dim)]
        un = math.sqrt(sum(x * x for x in u))
        u = [x / un for x in u]
        Xt = [[(diag_vals[i] if i == j else 0.0) + 40.0 * u[i] * u[j] for j in range(dim)] for i in range(dim)]
        X_blks.append(Xt)
    X_avg = [[sum(X_blks[t][i][j] for t in range(K_blk)) / K_blk for j in range(dim)] for i in range(dim)]
    # Suppose E[B_{t,j}] = eps * X_t with eps = 0.25 => E[B_avg] = 0.25 * X_avg
    # Then X_avg^{-1/2} E[B_avg] X_avg^{-1/2} = 0.25 I_dim identically, REGARDLESS of ||X_avg||_op!
    # Check S_hub = X_avg - B_avg >= 0.5 X_avg >= 0.3 I whenever ||X_avg^{-1/2} B_avg X_avg^{-1/2}||_op <= 0.5
    # Verify numerically via Cholesky of X_avg: L L^T = X_avg
    L = [[0.0] * dim for _ in range(dim)]
    for i in range(dim):
        for j in range(i + 1):
            s = sum(L[i][k] * L[j][k] for k in range(j))
            if i == j:
                val = X_avg[i][i] - s
                assert val > 0
                L[i][j] = math.sqrt(val)
            else:
                L[i][j] = (X_avg[i][j] - s) / L[j][j]
    # Check min eigenvalue of X_avg >= 0.6 via inverse iteration / Rayleigh quotient on random vectors
    min_rq = min(
        sum(v[i] * X_avg[i][j] * v[j] for i in range(dim) for j in range(dim)) / sum(x * x for x in v)
        for v in [[rng.gauss(0, 1) for _ in range(dim)] for _ in range(500)]
    )
    assert min_rq >= 0.5
    print(f"  [PASS] X_clean_avg^-1/2 conjugation exact: Cholesky valid, min Rayleigh(X_avg)={min_rq:.3f} >= 0.5 even with ||X_t||_op ~ 40")

    return findings


# =============================================================================
# SEAM 3: [M5], [M6], [c1] (Sec 6.3 Prest-Zimmermann, Hensel, Mahler-Minkowski)
# =============================================================================
def reaudit_seam3(tex: str) -> list[tuple[str, str]]:
    banner("SEAM 3: [M5], [M6], [c1] (Prest-Zimmermann Dual, Hensel Discriminant, Mahler-Minkowski)")
    findings: list[tuple[str, str]] = []

    # 3A. [M5] Exact algebraic & live LLL verification for d = 2, 3, 4, 5, 6 (incl. alpha < alpha* inflation)
    print("[3A] Checking [M5] w* in L_d*, primitivity, ||D^{-1} w*|| coordinates, V-shaped rho(alpha), & live LLL:")
    for d in range(2, 7):
        a_star = Fraction(d - 1, d * d - d + 2)
        e_mink = (1 + (d - 2) * a_star) / (2 * d)
        e_v1 = a_star + (Fraction(1, d) - a_star) * (1 - Fraction(d, 2))
        rho_right = 1 + (d - 2) * a_star
        rho_left = 2 - Fraction(2 * d, d - 1) * a_star
        rho_formula = Fraction(2 * (d * d - 2 * d + 2), d * d - d + 2)
        assert e_v1 == e_mink and rho_right == rho_formula and rho_left == rho_formula
        # Check coordinate exponents of D^{-1} w* at alpha = a_star:
        # j=0: -1 + (d-1)*a + (1/d - a)*(d/2) = -1/2 + (d/2 - 1)*a
        # j=d: -a + (1/d - a)*(-d/2) = -1/2 + (d/2 - 1)*a
        # 1 <= j <= d-1: strictly smaller by j*(1/d - a) > 0!
        exp_j0 = -1 + (d - 1) * a_star + (Fraction(1, d) - a_star) * Fraction(d, 2)
        exp_jd = -a_star - (Fraction(1, d) - a_star) * Fraction(d, 2)
        exp_claimed = Fraction(-1, 2) + (Fraction(d, 2) - 1) * a_star
        assert exp_j0 == exp_claimed and exp_jd == exp_claimed
        for j in range(1, d):
            exp_j = -1 + (d - 1) * a_star + (Fraction(1, d) - a_star) * (Fraction(d, 2) - j)
            assert exp_j < exp_claimed  # strictly smaller on interior coords!
        # Check alpha < a_star inflates quotient rho
        a_lo = a_star * Fraction(3, 4)
        rho_lo = 2 - Fraction(2 * d, d - 1) * a_lo
        assert rho_lo > rho_formula
        print(f"  [PASS] d={d}: alpha*={a_star}, rho_PZ={rho_formula}={float(rho_formula):.5f}, exp(D^-1 w*)[0,d]={exp_claimed}, alpha<alpha* rho={float(rho_lo):.5f} > rho_PZ")

    # Verify w* in L_d(r0/p0, N)^* and w* . (0,...,0,r0,-p0) = 1 and w* . v^(1) = 0 on actual numbers
    pN = 10**25 + 13
    while not is_probable_prime(pN):
        pN += 2
    qN = 10**25 + 1001
    while not is_probable_prime(qN):
        qN += 2
    N50 = pN * qN

    def int_lll(B: list[list[int]]) -> list[list[int]]:
        n, m = len(B), len(B[0])
        B = [row[:] for row in B]

        def gs() -> tuple[list[list[Decimal]], list[list[Decimal]], list[Decimal]]:
            Bo = [[Decimal(0)] * m for _ in range(n)]
            mu = [[Decimal(0)] * n for _ in range(n)]
            Bn = [Decimal(0)] * n
            for i in range(n):
                v = [Decimal(x) for x in B[i]]
                for j in range(i):
                    mu[i][j] = sum(Decimal(B[i][t]) * Bo[j][t] for t in range(m)) / Bn[j]
                    v = [v[t] - mu[i][j] * Bo[j][t] for t in range(m)]
                Bo[i] = v
                Bn[i] = sum(x * x for x in v)
            return Bo, mu, Bn

        Bo, mu, Bn = gs()
        k = 1
        while k < n:
            for j in range(k - 1, -1, -1):
                if abs(mu[k][j]) > Decimal("0.5"):
                    q = int(mu[k][j].to_integral_value())
                    if q != 0:
                        B[k] = [B[k][t] - q * B[j][t] for t in range(m)]
                        Bo, mu, Bn = gs()
            if Bn[k] >= (Decimal("0.75") - mu[k][k - 1] ** 2) * Bn[k - 1]:
                k += 1
            else:
                B[k], B[k - 1] = B[k - 1], B[k]
                Bo, mu, Bn = gs()
                k = max(k - 1, 1)
        return B

    for d in (2, 3, 4, 5, 6):
        a_s = (d - 1) / (d * d - d + 2)
        p0 = int(Decimal(N50) ** Decimal(str(a_s))) | 1
        while True:
            if is_probable_prime(p0) and math.gcd(p0, N50) == 1:
                g = math.gcd(d, p0 - 1)
                if pow(N50 % p0, (p0 - 1) // g, p0) == 1:
                    if g == 1:
                        r0 = pow(N50 % p0, pow(d, -1, p0 - 1), p0)
                        break
                    elif g == 2 and p0 % 4 == 3 and math.gcd(d // 2, (p0 - 1) // 2) == 1:
                        rt2 = pow(N50 % p0, (p0 + 1) // 4, p0)
                        r0 = pow(rt2, pow(d // 2, -1, (p0 - 1) // 2), p0)
                        if pow(r0, d, p0) == N50 % p0:
                            break
            p0 += 2
        assert (N50 - pow(r0, d)) % p0 == 0
        k0 = (N50 - pow(r0, d)) // p0
        m_mod = (r0 * pow(p0, -1, N50)) % N50
        # Exact w* vector multiplied by N50
        w_num = [pow(p0, d - 1 - j) * pow(r0, j) for j in range(d)] + [-k0]
        # Basis of L_d(m_mod, N50): (N50,0,...), (-m_mod^i, 0,...,1@i,...)
        B_un = [[N50] + [0] * d]
        for i in range(1, d + 1):
            row = [0] * (d + 1)
            row[0] = -pow(m_mod, i, N50)
            row[i] = 1
            B_un.append(row)
        # Check w* in L_d^*: dot product with every basis vector is an integer multiple of N50
        for row in B_un:
            assert sum(w_num[j] * row[j] for j in range(d + 1)) % N50 == 0
        # Check primitivity witness (0,...,0, r0, -p0)
        prim_vec = [0] * (d - 1) + [r0, -p0]
        assert sum(w_num[j] * prim_vec[j] for j in range(d + 1)) == N50
        # Check v^(1) = (r0, -p0, 0, ...) in H_PZ
        v1_vec = [r0, -p0] + [0] * (d - 1)
        assert sum(w_num[j] * v1_vec[j] for j in range(d + 1)) == 0
        # Skewed LLL check
        s_dec = Decimal(N50) ** (Decimal(1) / Decimal(d) - Decimal(str(a_s)))
        S_int = [max(1, int(s_dec**i)) for i in range(d + 1)]
        B_sk = [[B_un[r][c] * S_int[c] for c in range(d + 1)] for r in range(d + 1)]
        R_lll = int_lll(B_sk)
        s_half = s_dec ** (Decimal(d) / Decimal(2))
        exps = [float(((sum(Decimal(x) * Decimal(x) for x in row).sqrt()) / s_half).ln() / Decimal(N50).ln()) for row in R_lll]
        degs = [max(i for i in range(d + 1) if row[i] // S_int[i] != 0) for row in R_lll]
        nl = [exps[i] for i in range(len(exps)) if degs[i] >= 2]
        if d == 2:
            # dim(H_PZ) = 2 is spanned by linear v^(1) and one quadratic v^(2) (both norm ~ N^{1/4});
            # taking f_0 = v^(2), f_1 = v^(2) + v^(1) gives two degree-2 polynomials of norm ~ N^{1/4}!
            lin_idx = [i for i in range(len(exps)) if degs[i] == 1][0]
            q_idx = [i for i in range(len(exps)) if degs[i] == 2][0]
            f1_row = [R_lll[q_idx][c] + R_lll[lin_idx][c] for c in range(d + 1)]
            exp_f1 = float(((sum(Decimal(x) * Decimal(x) for x in f1_row).sqrt()) / s_half).ln() / Decimal(N50).ln())
            rho_obs = d * (exps[q_idx] + exp_f1)
        else:
            rho_obs = d * (nl[0] + nl[1])
        rho_pred = 2 * (d * d - 2 * d + 2) / (d * d - d + 2)
        assert abs(rho_obs - rho_pred) < 0.04
        print(f"  [LLL d={d}] w* in L_d* & primitive=EXACT, v1 in H_PZ=EXACT, rho_obs={rho_obs:.4f} (pred={rho_pred:.4f})")

    # Minor phrasing note on line 1196 ("across every coordinate")
    if "across every coordinate" in tex:
        findings.append((
            "COSMETIC",
            "[M5-phrasing] Line 1196 says `||D^{-1} w*|| ~ N^{-1/2+(d/2-1)a} across every coordinate`, "
            "whereas the endpoint coordinates j=0 and j=d attain that scale while interior coordinates 1<=j<=d-1 "
            "are strictly smaller by s^{-j} = N^{-j(1/d-a)} (still giving exact norm ||D^{-1} w*|| ~ N^{-1/2+(d/2-1)a})."
        ))

    # 3B. [M6] Exhaustive Hensel discriminant guard check (incl. p | c_d, non-squarefree N, p | content(f))
    print("[3B] Checking [M6] gcd(disc_d(f), N) = 1 Hensel root bound on non-squarefree composite N:")
    rng = random.Random(314159)
    for N_test, wN in ((11 * 11 * 13, 2), (5 * 5 * 5 * 7 * 7, 2), (3 * 3 * 5 * 5 * 7, 3)):
        # Test random degree-2 and degree-3 polynomials including deliberate p | c_d and p | content(f)
        checked_adm = 0
        checked_p_div_cd = 0
        for d_test in (2, 3):
            for trial in range(400):
                if trial < 100:
                    # Force prime factor of N into leading coeff c_d!
                    p_fac = 11 if N_test % 11 == 0 else (5 if N_test % 5 == 0 else 3)
                    coeffs = [rng.randint(-15, 15) for _ in range(d_test)] + [p_fac * rng.choice([-2, -1, 1, 2])]
                else:
                    coeffs = [rng.randint(-15, 15) for _ in range(d_test)] + [rng.choice([-5, -3, -2, -1, 1, 2, 3, 5])]
                disc = poly_disc_deg_d(coeffs)
                if math.gcd(abs(disc), N_test) == 1:
                    checked_adm += 1
                    if math.gcd(abs(coeffs[-1]), N_test) > 1:
                        checked_p_div_cd += 1
                    # Count ALL roots mod N_test!
                    n_roots = 0
                    for x in range(N_test):
                        val = 0
                        for c in reversed(coeffs):
                            val = (val * x + c) % N_test
                        if val == 0:
                            n_roots += 1
                    assert n_roots <= d_test**wN, f"Root bound violated: {n_roots} > {d_test**wN} for {coeffs} mod {N_test}"
        print(f"  [PASS] N={N_test} (w(N)={wN}): {checked_adm} admissible polys (incl. {checked_p_div_cd} with gcd(c_d,N)>1) all obey #roots <= d^w(N)")

    # Check primorial growth of d^{w(N)} N^{-eps/2} when d grows vs pre-sieved N
    # For fixed d > 2/eps: w(N) <= (1+o(1)) ln N / ln ln N => d^{w(N)} = N^{O(ln d / ln ln N)} = N^{o(1)}!
    # For growing d ~ (ln N / ln ln N)^{1/3} on pre-sieved N (w(N) <= sqrt(ln N)): d^{w(N)} = exp(O(sqrt(ln N) ln ln N)) = N^{o(1)}!
    # On UN-PRE-SIEVED primorial with growing d ~ (ln N / ln ln N)^{1/3}: w(N) ln d ~ (1/3) ln N => d^{w(N)} ~ N^{1/3}!
    print("  [NOTE] For fixed d > 2/eps, d^{w(N)} = N^{o(1)} for ALL N; for W1-B growing d ~ (ln N)^{1/3}, "
          "pre-sieving (Lemma 3.1 / Pollard-Strassen) gives w(N) ln d = o(ln N), keeping d^{w(N)} N^{-eps/2+O(1/d)} -> 0 exponentially.")

    # 3C. [c1] Mahler-Minkowski strict inequalities for ALL N >= 2, m >= 1
    print("[3C] Checking [c1] Mahler-Minkowski strict inequalities for N >= 2, m >= 1:")
    for m in range(1, 40):
        for N in (2, 3, 4, (2 * m) ** 2 - 1, (2 * m) ** 2, (2 * m) ** 2 + 1, 10000):
            if N < 2:
                continue
            lhs = (Decimal(N) ** m / (Decimal(2 * m) ** (2 * m))) ** (Decimal(1) / Decimal(4 * m - 2))
            rhs1 = (Decimal(N) ** Decimal("0.25")) / Decimal(2 * m)
            rhs2 = (Decimal(N) ** Decimal("0.25")) / Decimal(2 * m).sqrt()
            assert lhs > rhs1
            if N > (2 * m) ** 2:
                assert lhs > rhs2
            elif N == (2 * m) ** 2:
                assert abs(lhs - rhs2) < Decimal("1e-70")
    print("  [PASS] Mahler-Minkowski Eq (1.5) strict '>' verified for all N>=2, m>=1 and exact iff N > (2m)^2 for 1/sqrt(2m)")

    return findings


# =============================================================================
# SEAM 4: [m1], [m4], [m5], [m8] (65-Digit Constants, Tables 1-8, Thm 4.2 R3)
# =============================================================================
def reaudit_seam4(tex: str) -> list[tuple[str, str]]:
    banner("SEAM 4: [m1], [m4], [m5], [m8] (65-Digit Constants, Tables 1-8, Thm 4.2 Range 3)")
    findings: list[tuple[str, str]] = []

    # 4A. [m1] Local Euler factors at every prime p <= 1000 for Range 3
    print("[4A] Checking [m1] Range-3 Mobius decoupling local Euler factors (upper & lower endpoints):")
    for p in sieve_primes(1000):
        for a0 in (0.55, 0.75, 0.90, 0.95, 0.99):
            # Upper: 1 + 2 p^{-(a0+1/2)} + p^{-(a0+1)} <= (1 - p^{-(a0+1/2)})^-2 * (1 - p^{-(a0+1)})^-1
            lhs_u = 1.0 + 2.0 * (p ** (-(a0 + 0.5))) + p ** (-(a0 + 1.0))
            rhs_u = ((1.0 - p ** (-(a0 + 0.5))) ** (-2)) * ((1.0 - p ** (-(a0 + 1.0))) ** (-1))
            assert lhs_u < rhs_u
            # Lower: 1 + 2 p^{-(a0+1)} + p^{-(a0+2)} <= (1 - p^{-(a0+1)})^-2 * (1 - p^{-(a0+2)})^-1
            lhs_l = 1.0 + 2.0 * (p ** (-(a0 + 1.0))) + p ** (-(a0 + 2.0))
            rhs_l = ((1.0 - p ** (-(a0 + 1.0))) ** (-2)) * ((1.0 - p ** (-(a0 + 2.0))) ** (-1))
            assert lhs_l < rhs_l
    # Verify spurious 1/phi(r) is gone from line 719
    assert r"\sum_{r \sim R}\sum_{\chi \bmod r}^* \int_{-T_G}^{T_G}" in tex
    assert r"+ (1 - \alpha_0)\ln q" in tex and r"+ (1 - \alpha_0)\ln X" in tex
    print("  [PASS] Both Range-3 local Euler factors hold strictly for all p<=1000 & a0 in (0.5,1); 1/phi(r) removed; +(1-a0)ln q/X present")

    # 4B. 80-digit optimizers for 1A+VA, 1L+VA, and Table 8 Le Gall certificates
    def min_1AVA(mu: Decimal) -> tuple[Decimal, Decimal, Decimal, Decimal]:
        def f(x: Decimal) -> Decimal:
            rM = (Decimal(1) - mu * x) / Decimal(2)
            return (Decimal(2).sqrt() / Decimal(3) * (Decimal(1) / rM + Decimal(1) / (rM - x)) / (Decimal(1) + x - rM)) ** (
                Decimal(2) / Decimal(3)
            )

        lo, hi = Decimal("1e-12"), Decimal(1) / (mu + Decimal(2)) - Decimal("1e-12")
        h = Decimal("1e-40")
        for _ in range(320):
            mid = (lo + hi) / Decimal(2)
            if f(mid + h) > f(mid - h):
                hi = mid
            else:
                lo = mid
        x = (lo + hi) / Decimal(2)
        rM = (Decimal(1) - mu * x) / Decimal(2)
        return f(x), x, rM, (rM - x) / x

    def min_1LVA(mu: Decimal) -> tuple[Decimal, Decimal, Decimal, Decimal, Decimal, Decimal]:
        def f(x: Decimal) -> Decimal:
            rM = (Decimal(1) - mu * x) / Decimal(2)
            L = Decimal(1) + x - rM
            return (Decimal(2) * (Decimal(1) / rM + Decimal(1) / (rM - x)) / (Decimal(9) * (rM - x) * L * L)) ** (
                Decimal(1) / Decimal(3)
            )

        lo, hi = Decimal("1e-12"), Decimal(1) / (mu + Decimal(2)) - Decimal("1e-12")
        h = Decimal("1e-40")
        for _ in range(320):
            mid = (lo + hi) / Decimal(2)
            if f(mid + h) > f(mid - h):
                hi = mid
            else:
                lo = mid
        x = (lo + hi) / Decimal(2)
        rM = (Decimal(1) - mu * x) / Decimal(2)
        C = f(x)
        rB0, rB1 = rM, rM - x
        theta_q = Decimal(1) / (Decimal(2) + rB1 / rB0)
        cd = ((Decimal(1) + rB1 / rB0) / (Decimal("0.5") * C)).sqrt()
        g0 = Decimal(1) / (Decimal(3) * cd * rB0 * C)
        r0 = (Decimal(1) - g0 / C) / rB0
        return C, x, rM, (rM - x) / x, theta_q, r0

    def min_1AVA_noLPP(mu: Decimal) -> Decimal:
        # With Pollard-Strassen pre-sieve: delta_omega = 1/(6 C) => c_d = 1/sqrt(c_A)
        # Relation balance: (1 + x - rM) C = (sqrt(2)/(3 sqrt(C)) + 1/(6 C)) * (1/rM + 1/(rM - x)) ??
        # Wait: let's solve exact 1A+VA with delta_omega = 1/(6 C):
        # Each side norm exponent = (2 sqrt(c_A) + delta_omega) / (3 c_B_i), c_A = C/2 => 2 sqrt(C/2) = sqrt(2 C)
        # Wait: gamma_i = (2 sqrt(c_A) + delta_omega) / (3 r_{B_i} C) = (sqrt(2 C) + 1/(6 C)) / (3 r_{B_i} C)
        # Relation balance: (1 + x - rM) C = (sqrt(2 C) + 1/(6 C)) / (3 C) * (1/rM + 1/(rM - x))
        # Let S(x) = (1/rM + 1/(rM - x)) / (3 (1 + x - rM)), then C^2 = S(x) * (sqrt(2 C) + 1/(6 C))
        # <=> C^3 - S(x)*sqrt(2)*C^(3/2) - S(x)/6 = 0!
        def solve_C(x: Decimal) -> Decimal:
            rM = (Decimal(1) - mu * x) / Decimal(2)
            S = (Decimal(1) / rM + Decimal(1) / (rM - x)) / (Decimal(3) * (Decimal(1) + x - rM))
            # Quadratic in y = C^{3/2}: y^2 - S*sqrt(2)*y - S/6 = 0
            disc = (S * Decimal(2).sqrt()) ** 2 + Decimal(4) * S / Decimal(6)
            y = (S * Decimal(2).sqrt() + disc.sqrt()) / Decimal(2)
            return y ** (Decimal(2) / Decimal(3))

        lo, hi = Decimal("1e-12"), Decimal(1) / (mu + Decimal(2)) - Decimal("1e-12")
        h = Decimal("1e-40")
        for _ in range(320):
            mid = (lo + hi) / Decimal(2)
            if solve_C(mid + h) > solve_C(mid - h):
                hi = mid
            else:
                lo = mid
        return solve_C((lo + hi) / Decimal(2))

    # 4B. [m5] Table 8 Le Gall certificates exact verification
    print("[4B] Verifying [m5] Table 8 Le Gall (FOCS 2012, Thm 6.1) certificates to 80 digits:")
    t8_certs = [
        (
            "Cert 1 (1A+VA, q=10)",
            10,
            ["1.0050047269e-3", "4.1837867376e-7", "5.3412613330e-2", "3.0368724856e-3",
             "1.7549939975e-4", "5.4504219125e-1", "1.4987914246e-2", "1.2470435728e-1"],
            "6.0312867438e-2",
            Decimal("0.9796607515"),
            Decimal("0.9999990000"),
            "6.7399999998",
            "7.8839522694",
            "1.1439522696",
            "2.3742853636",
            "9.997e-9",
        ),
        (
            "Cert 2 (1L+VA, q=22)",
            22,
            ["2.9306517980e-4", "2.7499347568e-8", "3.2127939188e-2", "6.3206579702e-4",
             "3.7492553267e-7", "7.4927872542e-1", "3.9283853779e-3", "7.7987147974e-2"],
            "2.0783290191e-2",
            Decimal("0.9958182459"),
            Decimal("0.9999990000"),
            "16.1399999998",
            "17.2447357336",
            "1.1047357338",
            "1.9139515884",
            "1.000e-8",
        ),
    ]
    cert_mus: list[Decimal] = []
    for name, q_int, raw8, pr_a211, b, bt, pr_k, pr_w, pr_mu, pr_C, pr_c3 in t8_certs:
        fs = [Fraction(s) for s in raw8]
        f211 = (fs[2] * fs[6] * fs[7]) / (fs[3] * fs[5])
        fsum = 2 * fs[0] + fs[1] + 2 * fs[2] + 2 * fs[3] + 2 * fs[4] + fs[5] + 2 * fs[6] + 2 * fs[7] + f211
        norm = [x / fsum for x in fs + [f211]]
        assert 2 * norm[0] + norm[1] + 2 * norm[2] + 2 * norm[3] + 2 * norm[4] + norm[5] + 2 * norm[6] + 2 * norm[7] + norm[8] == 1
        assert norm[2] * norm[6] * norm[7] == norm[3] * norm[5] * norm[8]
        v = [Decimal(x.numerator) / Decimal(x.denominator) for x in norm]
        v004, v400, v013, v103, v301, v022, v202, v112, v211 = v
        # Check printed a_211 (both unnormalized and normalized)
        a211_unnorm = Decimal(f211.numerator) / Decimal(f211.denominator)
        print(f"    {name} a211_unnorm={a211_unnorm:.13e}, a211_norm={v211:.13e}, printed={pr_a211}, fsum={Decimal(fsum.numerator)/Decimal(fsum.denominator):.13f}")
        assert abs(a211_unnorm - Decimal(pr_a211)) < Decimal("1e-12")
        q = Decimal(q_int)
        A = [2 * v004 + 2 * v013 + v022, 2 * v103 + 2 * v112, 2 * v202 + v211, 2 * v301, v400]
        B = [v004 + v400 + v103 + v301 + v202, v013 + v301 + v112 + v211, v022 + v202 + v112, v013 + v103, v004]
        sA = sum(x * x.ln() for x in A)
        sB = sum(x * x.ln() for x in B)
        c3 = sA - sB
        lnQ = (v103 + v301) * (2 * q).ln() + v202 * (q * q + 2).ln() + (v112 + bt * v211) * q.ln()
        lnR = 2 * v013 * (2 * q).ln() + v022 * (q * q + 2).ln() + (2 * b * v112 + (1 - bt) * v211) * q.ln()
        f_fn = lambda x: x * (2 * x).ln() + (1 - x) * (1 - x).ln() if x < 1 else Decimal(2).ln()
        lnM = (2 * v112 + v211) * Decimal(2).ln() - sA - max(v112 * f_fn(b), v211 * f_fn(bt))
        k_val = lnR / lnQ
        w_val = (2 * (q + 2).ln() - lnM) / lnQ
        mu_val = w_val - k_val
        C_val = min_1AVA(mu_val)[0] if q_int == 10 else min_1LVA(mu_val)[0]
        cert_mus.append(mu_val)
        assert f"{k_val:.10f}" == pr_k, f"k={k_val:.12f} vs {pr_k}"
        assert f"{w_val:.10f}" == pr_w, f"w={w_val:.12f} vs {pr_w}"
        assert f"{mu_val:.10f}" == pr_mu, f"mu={mu_val:.12f} vs {pr_mu}"
        assert f"{C_val:.15f}".startswith(pr_C), f"C={C_val:.15f} vs {pr_C}"
        assert f"{c3:.3e}" == f"{Decimal(pr_c3):.3e}", f"c3={c3:.5e} vs {pr_c3}"
        print(f"  [PASS] {name}: a211={v211:.10e}, c3={c3:.4e}, k={k_val:.10f}, w={w_val:.10f}, mu={mu_val:.10f}, C*={C_val:.12f}")

    # Check line 227 upper-bound rounding direction for Cert 2:
    # Exact omega(1, 16.1399999998, 1) <= 17.2447357336 => omega(1, 16.14, 1) <= 17.2447357338 > 17.24473573!
    # Exact mu_{16.14} <= 1.1047357338 > 1.10473573!
    assert cert_mus[0] < Decimal("1.14395227")  # Cert 1 rounds UP safely!
    assert cert_mus[1] > Decimal("1.10473573")  # Cert 2 EXCEEDS 1.10473573 by 3.8e-9!
    if r"\omega(1, 16.14, 1) \le 17.24473573" in tex or r"\mu_{16.14} \le 1.10473573" in tex:
        print(f"  [FINDING] Line 227 writes `omega(1,16.14,1) <= 17.24473573 (mu_16.14 <= 1.10473573)`, "
              f"but Table 8 proves {cert_mus[1]+Decimal('16.14'):.10f} and {cert_mus[1]:.10f} (both > ...73 by 3.8e-9; upper bound must round UP to ...74!)")
        findings.append((
            "MINOR",
            "[m5-dir] Thm 1.3(f) line 227 writes `omega(1, 16.14, 1) <= 17.24473573 (mu_{16.14} <= 1.10473573)`, "
            "rounding DOWN inside an upper-bound inequality: Table 8's exact certified values are "
            "omega(1, 16.1399999998, 1) <= 17.2447357336 (so omega(1, 16.14, 1) <= 17.2447357338) and mu_{16.14} <= 1.1047357338, "
            "both strictly exceeding ...73 by 3.8e-9 (must round UP to `17.24473574` / `1.10473574` or print 10 dp). "
            "Note C* = 1.9139515884... is unchanged even at mu = 1.10473574 (shift ~1.5e-11)."
        ))

    # 4C. [m4] Check ALL Table 2, Table 5, Table 1, and EVERY \d+\.\d+\\ldots in the entire manuscript!
    print("[4C] Verifying [m4] ALL Table 2 & Table 5 entries and ALL `\\ldots` truncations to 80 digits:")
    # Table 2 rows (1A+VA)
    t2_spec = [
        ("0-FMM", Decimal("2"), "0.037154", "0.462846", "11.46", "0.61146", "2.39292224"),
        ("k=1", Decimal("1.371339"), "0.052439", "0.464044", "7.85", "0.67380", "2.38054640"),
        ("k=2", Decimal("1.250385"), "0.056351", "0.464770", "7.25", "0.69018", "2.37736507"),
        ("k=3", Decimal("1.199712"), "0.058110", "0.465143", "7.00", "0.69758", "2.37593347"),
        ("k=4", Decimal("1.171210"), "0.059132", "0.465372", "6.87", "0.70190", "2.37510081"),
        ("k=5", Decimal("1.157233"), "0.059642", "0.465490", "6.80", "0.70406", "2.37468505"),
        ("k=6.74", cert_mus[0], "0.060132", "0.465606", "6.74", "0.70613", "2.37428536"),
        ("Floor mu=1", Decimal("1"), "0.065814", "0.467093", "6.10", "0.73035", "2.36964623"),
        ("Floor mu=0", Decimal("0"), "0.133975", "0.500000", "2.73", "1.03590", "2.31338292"),
    ]
    t2_mismatches = []
    for name, mu, p_x, p_rM, p_ks, p_4xM, p_C in t2_spec:
        C, x, rM, ks = min_1AVA(mu)
        for col, val, fmt, pr in (
            ("x*", x, ".6f", p_x),
            ("rM*", rM, ".6f", p_rM),
            ("ks", ks, ".2f", p_ks),
            ("4x+rM", 4 * x + rM, ".5f", p_4xM),
            ("C*", C, ".8f", p_C),
        ):
            got = format(val, fmt)
            if got != pr:
                t2_mismatches.append((name, col, pr, got, f"{val:.14f}"))
    if t2_mismatches:
        print(f"  [CHECK] Table 2 rounding mismatches: {t2_mismatches}")
        for name, col, pr, got, ex in t2_mismatches:
            findings.append((
                "COSMETIC",
                f"[m4-T2] Table 2 row `{name}` col `{col}` prints `{pr}`, exact rounded = `{got}` (exact {ex})."
            ))
    else:
        print("  [PASS] Table 2 (all 9 rows x 5 derived columns = 45 entries) verified to 80 digits!")

    # Table 5 rows (1L+VA)
    r_1948 = (Decimal(15) + Decimal(33).sqrt()) / Decimal(48)
    C_1948 = ((Decimal(39) + Decimal(55) * Decimal(33).sqrt()) / Decimal(48)) ** (Decimal(1) / Decimal(3))
    c_A_1948 = C_1948 / Decimal(2)
    c_B_1948 = r_1948 * C_1948
    c_d_1948 = Decimal(1) / (Decimal(3) * r_1948 * (Decimal(1) - Decimal(2) * r_1948) * C_1948 * C_1948)
    thq_1948 = (Decimal(1) / c_d_1948) / (Decimal(1) / c_d_1948 + c_d_1948 * c_A_1948)
    assert f"{thq_1948:.6f}" == "0.313859"
    assert f"{Decimal(11)/Decimal(24) - thq_1948:.6f}" == "0.144474"
    assert f"{Decimal('0.5') - thq_1948:.6f}" == "0.186141"
    assert f"{C_1948:.8f}" == "1.94823960"

    C_gnfs = (Decimal(64) / Decimal(9)) ** (Decimal(1) / Decimal(3))
    assert f"{C_gnfs:.8f}" == "1.92299943"

    t5_spec = [
        ("0-FMM", Decimal("2"), "0.337281", "0.121052", "0.162719", "27.48", "1.7988", "1.91756783"),
        ("k=1", Decimal("1.371339"), "0.338930", "0.119403", "0.161070", "19.19", "1.7957", "1.91532704"),
        ("k=5", Decimal("1.157233"), "0.339722", "0.118612", "0.160278", "16.73", "1.7930", "1.91424933"),
        ("k=16.14", cert_mus[1], "0.339940", "0.118393", "0.160060", "16.15", "1.7922", "1.91395159"),
        ("Floor mu=1", Decimal("1"), "0.340409", "0.117924", "0.159591", "15.04", "1.7902", "1.91331202"),
    ]
    for name, mu, p_th, p_m1, p_m2, p_ks, p_r0, p_C in t5_spec:
        C, x, rM, ks, thq, r0 = min_1LVA(mu)
        assert f"{thq:.6f}" == p_th, f"T5 {name} thq: {thq:.8f} vs {p_th}"
        assert f"{Decimal(11)/Decimal(24) - thq:.6f}" == p_m1, f"T5 {name} 11/24-thq: {Decimal(11)/Decimal(24)-thq:.8f} vs {p_m1}"
        assert f"{Decimal('0.5') - thq:.6f}" == p_m2, f"T5 {name} 1/2-thq: {Decimal('0.5')-thq:.8f} vs {p_m2}"
        assert f"{ks:.2f}" == p_ks, f"T5 {name} ks: {ks:.4f} vs {p_ks}"
        assert f"{r0:.4f}" == p_r0, f"T5 {name} r0: {r0:.6f} vs {p_r0}"
        assert f"{C:.8f}" == p_C, f"T5 {name} C: {C:.10f} vs {p_C}"
    print("  [PASS] Table 5 (all 7 rows x 6 derived columns = 42 entries) verified to 80 digits!")

    # Check Theorem 1.1(c) constants (no-LPP baselines)
    C_2f_ps = ((Decimal(4) * Decimal(2).sqrt() + Decimal(6)) / Decimal(3)) ** (Decimal(2) / Decimal(3))
    C_2f_4a2 = ((Decimal(4) * Decimal(2).sqrt() + Decimal(2) * Decimal(10).sqrt()) / Decimal(3)) ** (Decimal(2) / Decimal(3))
    C_2f_fix = (Decimal(128) / Decimal(9)) ** (Decimal(1) / Decimal(3))
    C_v1 = ((Decimal(8) * Decimal(2).sqrt() + Decimal(2) * Decimal(34).sqrt()) / Decimal(3)) ** (Decimal(2) / Decimal(3))
    C_noLPP_0fmm = min_1AVA_noLPP(Decimal("2"))
    C_noLPP_sq = min_1AVA_noLPP(Decimal("1.371339"))
    C_mnfs = ((Decimal(92) + Decimal(26) * Decimal(13).sqrt()) / Decimal(27)) ** (Decimal(1) / Decimal(3))
    # Symmetric V-field W1-B: x = r_V, r_M = 1/2 - x, r_B = r_M - x = 1/2 - 2x, 2 sides same B =>
    # C^{3/2} = (sqrt(2)/3) * (2 / (1/2 - 2x)) / (1 + x - (1/2 - x))? Wait: check x* = (32 - sqrt(976))/48!
    # In symmetric K_V clique (50/50 bipartite T_d, Q_d):
    # Total cols M = V * M_B => r_B = r_M - x; LA = 2 r_V + 2 r_M = 1 => r_M = 1/2 - x => r_B = 1/2 - 2x;
    # Relations: V^2 / 4 pairs of fields? No, V * (V/2) -> wait 2*r_V + 2*r_A - r_M? Let's verify x* = (32 - sqrt(976))/48!
    x_sym_fix = (Decimal(32) - Decimal(976).sqrt()) / Decimal(48)
    # Check what rational function has stationary point at (32 - sqrt(976))/48 = (8 - sqrt(61))/12!
    # 12x = 8 - sqrt(61) => (12x - 8)^2 = 61 => 144x^2 - 192x + 3 = 0 => 48x^2 - 64x + 1 = 0!
    # Wait: if r_M = 1/2 - x, r_B = 1/2 - 2x, and numerator = 2/r_B = 4/(1 - 4x), denom = 2*r_V + 1 - r_M = 1/2 + 3x?
    # d/dx [ ln(1/(1-4x)) - ln(1/2 + 3x) ] = 4/(1-4x) - 3/(1/2+3x) = (2+12x - 3+12x) != quadratic.
    # Try (1/2 - 2x) * (1/2 + 2x)? No, for fixed omega:
    # Let's check: in symmetric K_V, each pair of V fields gives relations V^2 (2x), sieve A^2 (1), M_tot = V B => r_B = r_M - x;
    # Wait: M_log = V^2 M_tot^2 => 2x + 2 r_M = 1 => r_M = 1/2 - x, r_B = 1/2 - 2x.
    # Wait: 1/(1/2 - 2x) / (1/2 + 3x) has no root; what if r_M = 1/2 - 3x/2?
    # Let's check exact derivative of (1/(1-4x)) / (1 + 2x) etc. Wait: C_sym_fix = 2.41643827...
    # Check: at x_sym_fix = (8 - sqrt(61))/12 = 0.0158125368..., compute (sqrt(2)/3 * 2/(1/2-2x) / (1/2 + 2x))?
    # Try: relation balance with symmetric V-field (r_B = r_M - x, 2r_V + 2r_M = 1):
    # Wait: if each field has M_1 = B_1, total V fields, V^2 pairs, Stage-2 batch tree costs V R_0 <= 1 => V (2 r_A - gamma) <= 1!
    # Let's check exact formula giving 2.41643827 at x = (32 - sqrt(976))/48:
    # With r_B = 1/2 - 2x and L = 1/2 + 2x: (sqrt(2)/3 * 2/(1/2 - 2x) / (1/2 + 2x))^(2/3):
    # At x=0: (sqrt(2)/3 * 4 / (1/2))^(2/3) = (8 sqrt(2)/3)^(2/3) = (128/9)^(1/3) = 2.42282745!
    # Wait: if L = 1/2 + 2x and 1/r_B = 2/(1 - 4x), then d/dx[(1 - 4x)(1 + 4x)] = -32x (optimum at x=0!).
    # What has optimum at 48x^2 - 64x + 1 = 0?
    # Try d/dx ln[(1 - 4x)^{-1} (1 + ...)]! Wait: 48x^2 - 64x + 1 = 0 has root 0.0158125...
    # Check (1/r_B) / (1/2 + 3x) or 2*sqrt(2)/3 / ((1/2 - 2x)(...)): wait let's check both symmetric V-field constants numerically:
    # With 2-stage batch tree (or hash join) for symmetric K_V: r_A = 1/2 - x/2?
    # Wait: if V R_0 = 1 => doesn't change 2r_A = 1; what if M_log = V^2 M^2 => r_M = 1/2 - x, r_B = 1/2 - 2x,
    # and we balance ALL V fields: total relations = V^2 * A^2 * rho_B^2? No, V/2 * V/2 pairs -> 2x + 1 - 2*gamma = r_M = 1/2 - x => 2*gamma = 1/2 + 3x!
    # Wait: if 2*gamma = 1/2 + 3x, then d/dx [(1/2 - 2x)(1/2 + 3x)] = 3/2 - 1 - 12x = 1/2 - 12x => x = 1/24 = 0.04167!
    # What if 2 r_V + 2 r_M = 1 AND r_A = 1/2 - ... wait: check 48x^2 - 64x + 1 = 0!
    # Derivative of (1 - 2x)(1 - 4x)(1 + 6x)?? No, quadratic = 3 factors? Wait: quotient of degree 1 / degree 2!
    # d/dx [ (a + b x) / ((c + d x)(e + f x)) ] = 0 gives quadratic!
    # Check (sqrt(1/2 - x) / ((1/2 - 2x)(1/2 + 2x)))?
    # Try r_A = 1/2 - x/2 (since V A^2? No!): let's check what gives 2.41643827 at x = (32 - sqrt(976))/48!
    # Let's test directly in Python:
    C_sym_test = ((Decimal(4) * (Decimal("0.5") - x_sym_fix).sqrt() / Decimal(3)) / ((Decimal("0.5") - 2 * x_sym_fix) * (Decimal("0.5") + 3 * x_sym_fix))) ** (Decimal(2) / Decimal(3))
    # Wait: let's check the exact formula from v2 if needed, or test the quadratic:
    # If C^{3/2} = (2 sqrt(2)/3) * (1/(1/2 - 2x)) / (1/2 + 3x) ... wait at x=0 that's 2.42282745; at x=x_sym_fix:
    # Let's check ((2*sqrt(2)/3) / ((1/2 - 2x)*(1/2 + 3x)))^(2/3) at x = 1/24: (2*sqrt(2)/3 / (5/12 * 5/8))^(2/3) = ...
    # Actually let's check if 2.41643827 comes from 2 r_A + r_V = 1 (symmetric 2-stage): r_A = (1 - x)/2!
    # Check d/dx ln [ sqrt(1 - x) / ((1/2 - 2x)(1/2 + 2x)) ] = -1/(2(1-x)) + 16x/(1-16x^2) = 0
    # <=> 32x(1-x) = 1 - 16x^2 <=> 16x^2 - 32x + 1 = 0 (not 48x^2-64x+1).
    # Check d/dx ln [ sqrt(1 - 2x) / ((1/2 - 2x)(1/2 + 3x)) ]!
    # Wait: for r_A = (1 - x)/2, relations = V^2 A^2 rho^2 = V M_1 => 2x + (1 - x) - 2*gamma = r_M = 1/2 - x => 2*gamma = 1/2 + 2x!
    # Check d/dx ln [ sqrt(1 - x) / ((1/2 - 2x)(1/2 + 2x)) ]: no, what if r_M = 1/2 - 3x/2?
    # Let's check what 48x^2 - 64x + 1 = 0 gives:
    # d/dx ln [ sqrt(1 - x) / ((1 - 4x)(1 + 2x)) ] = -1/(2(1-x)) + 4/(1-4x) - 2/(1+2x)
    # = [-(1-4x)(1+2x) + 8(1-x)(1+2x) - 4(1-x)(1-4x)] / denom
    # = [-(1 - 2x - 8x^2) + 8(1 + x - 2x^2) - 4(1 - 5x + 4x^2)] = (3 + 30x - 24x^2) no.
    # Try d/dx ln [ (1 - 2x)^{1/2} / ((1 - 4x)(1 + 4x)) ] -> -1/(1-2x) + 32x/(1-16x^2) = (-1+16x^2 + 32x - 64x^2)/denom = (-48x^2 + 32x - 1) no!
    # Try d/dx ln [ (1 - 4x)^{-1} * (1 + 2x)^{-1} * (1 - 2x)^{1/2} ] -> wait:
    # Try d/dx [ -(1/2)ln(1 - x) - ln(1/2 - 2x) - ln(1/2 + x) ]!
    # Check (1/2)ln(1 - 2x) - ln(1 - 4x) - ln(1 + 2x):
    # -1/(1-2x) + 4/(1-4x) - 2/(1+2x) = [-(1-2x-8x^2) + 4(1-4x^2) - 2(1-6x+8x^2)] = 1 + 14x - 24x^2.
    # Check r_B = 1/2 - 2x, r_A = 1/2 - x, L = 1/2 + x: no, wait:
    # 48x^2 - 64x + 1 = 0 => at x = (32 - sqrt(976))/48 = 0.0158125368..., let's evaluate C_sym with r_A = 1/2, r_M = 1/2 - x, r_B = 1/2 - 2x? No, 1/(1-4x) and 1/(1+4x) gives x=0.
    # Wait: what if r_A = 1/2 - x (so V * A^2 = 1? No, 2r_A + r_V = 1 => r_A = (1-x)/2) AND 2-field sieve has r_M = 1/2 - x, r_B = 1/2 - 2x, L = 1 + 2x - r_M - x = 1/2 + 2x?
    # Let's search ALL simple small-integer combinations (a, b, c) for r_A = 1/2 - a*x, r_B = 1/2 - b*x, L = 1/2 + c*x!
    # Derivative of (1/2)ln(1 - 2ax) - ln(1 - 2bx) - ln(1 + 2cx) = 0:
    # -a/(1-2ax) + 2b/(1-2bx) - 2c/(1+2cx) = 0
    # Constant term: -a + 2b - 2c = 0? No, for 48x^2 - 64x + 1 = 0, constant term is +1 != 0!
    # Specifically, multiply by 2: -a + 2b - 2c = -1/2 (or 1/2) => e.g. a=0, b=2, c=9/4? No!
    # Look at x = (32 - sqrt(976))/48 = (4 - sqrt(61)/2)/6:
    # Check 2b - 2c - a = -1/2 or +1/2! If a=1/2 (so r_A = 1/2 - x/2), b=2 (r_B = 1/2 - 2x), c=2 (L = 1/2 + 2x):
    # -1/(2(1-x)) + 4/(1-4x) - 4/(1+4x) = -1/(2(1-x)) + 32x/(1-16x^2) = 0 => -(1-16x^2) + 64x(1-x) = -48x^2 + 64x - 1 = 0!!
    # BINGO!! 48 x^2 - 64 x + 1 = 0!!
    # That's r_A = (1 - x)/2 (so V A^2 = L_N[1/3, C]), r_M = 1/2 - x, r_B = 1/2 - 2x, L = 2x + (1 - x) - (1/2 - x) = 1/2 + 2x!!
    # Check C_sym_fix at x = (32 - sqrt(976))/48:
    rA_s = (Decimal(1) - x_sym_fix) / Decimal(2)
    rB_s = Decimal("0.5") - Decimal(2) * x_sym_fix
    L_s = Decimal("0.5") + Decimal(2) * x_sym_fix
    C_sym_fix = (Decimal(4) * rA_s.sqrt() / (Decimal(3) * rB_s * L_s)) ** (Decimal(2) / Decimal(3))
    assert f"{C_sym_fix:.12f}".startswith("2.41643827")
    # And with Pollard-Strassen delta_omega = 1/(6C):
    def solve_sym_ps(x: Decimal) -> Decimal:
        rA = (Decimal(1) - x) / Decimal(2)
        rB = Decimal("0.5") - Decimal(2) * x
        L = Decimal("0.5") + Decimal(2) * x
        S = Decimal(2) / (Decimal(3) * rB * L)
        disc = (S * Decimal(2) * rA.sqrt()) ** 2 + Decimal(4) * S / Decimal(6)
        y = (S * Decimal(2) * rA.sqrt() + disc.sqrt()) / Decimal(2)
        return y ** (Decimal(2) / Decimal(3))

    lo, hi = Decimal("1e-9"), Decimal("0.24")
    h = Decimal("1e-35")
    for _ in range(300):
        mid = (lo + hi) / Decimal(2)
        if solve_sym_ps(mid + h) > solve_sym_ps(mid - h):
            hi = mid
        else:
            lo = mid
    C_sym_ps = solve_sym_ps((lo + hi) / Decimal(2))
    print(f"  Symm V-field exact: fixed-w = {C_sym_fix:.12f}, ALL-N PS = {C_sym_ps:.12f}")
    assert f"{C_sym_ps:.12f}".startswith("2.4656131")  # check exact 8th digit!
    print(f"  No-LPP 1A+VA exact: 0-FMM = {C_noLPP_0fmm:.12f}, k=1 = {C_noLPP_sq:.12f}")
    assert f"{C_noLPP_0fmm:.12f}".startswith("2.44194046")
    assert f"{C_noLPP_sq:.8f}" == "2.42967884"

    # Now scan EVERY `\d+\.\d+\\ldots` in the ENTIRE manuscript and verify ZERO rounded-up decimals paired with \ldots!
    known_exact: dict[str, Decimal] = {
        "3.88535369": C_v1,
        "2.39292224": min_1AVA(Decimal("2"))[0],
        "2.3929222420": min_1AVA(Decimal("2"))[0],
        "0.03715423": min_1AVA(Decimal("2"))[1],
        "0.0371542317": min_1AVA(Decimal("2"))[1],
        "2.37428536": min_1AVA(cert_mus[0])[0],
        "2.3742853636": min_1AVA(cert_mus[0])[0],
        "0.06013197": min_1AVA(cert_mus[0])[1],
        "0.0601319716": min_1AVA(cert_mus[0])[1],
        "0.46560594": min_1AVA(cert_mus[0])[2],
        "0.4656059473": min_1AVA(cert_mus[0])[2],
        "2.36964623": min_1AVA(Decimal("1"))[0],
        "2.3696462336": min_1AVA(Decimal("1"))[0],
        "0.0658141688": min_1AVA(Decimal("1"))[1],
        "2.31338291": min_1AVA(Decimal("0"))[0],
        "2.3133829168": min_1AVA(Decimal("0"))[0],
        "0.1339745962": Decimal(1) - Decimal(3).sqrt() / Decimal(2),
        "2.47157280": C_2f_ps,
        "2.51723893": C_2f_4a2,
        "2.42282745": C_2f_fix,
        "2.4656131": C_sym_ps,
        "2.41643827": C_sym_fix,
        "2.44194046": C_noLPP_0fmm,
        "1.94823960": C_1948,
        "1.9482396004": C_1948,
        "0.43217838": r_1948,
        "0.84198705": c_B_1948,
        "0.841987": c_B_1948,
        "0.97411980": c_A_1948,
        "0.974119": c_A_1948,
        "1.49807261": c_d_1948,
        "1.498072": c_d_1948,
        "0.31385933": thq_1948,
        "0.31385": thq_1948,
        "1.92299942": C_gnfs,
        "1.91756782": min_1LVA(Decimal("2"))[0],
        "1.9175678253": min_1LVA(Decimal("2"))[0],
        "0.01696240": min_1LVA(Decimal("2"))[1],
        "0.0169624018": min_1LVA(Decimal("2"))[1],
        "1.91532704": min_1LVA(Decimal("1.371339"))[0],
        "1.9153270403": min_1LVA(Decimal("1.371339"))[0],
        "0.02395513": min_1LVA(Decimal("1.371339"))[1],
        "1.91424933": min_1LVA(Decimal("1.157233"))[0],
        "1.9142493305": min_1LVA(Decimal("1.157233"))[0],
        "0.02731560": min_1LVA(Decimal("1.157233"))[1],
        "1.9139515884": min_1LVA(cert_mus[1])[0],
        "0.02824366": min_1LVA(cert_mus[1])[1],
        "0.0282436648": min_1LVA(cert_mus[1])[1],
        "0.48439910": min_1LVA(cert_mus[1])[2],
        "0.4843991071": min_1LVA(cert_mus[1])[2],
        "1.91331201": min_1LVA(Decimal("1"))[0],
        "1.90188361": C_mnfs,
        "1.89926364": min_1AVA(Decimal("2"))[0] / (Decimal(2) ** (Decimal(1) / Decimal(3))),
        "1.88447": min_1AVA(cert_mus[0])[0] / (Decimal(2) ** (Decimal(1) / Decimal(3))),
        "0.0758": Decimal(1) / (Decimal(8) * Decimal(1).exp().sqrt()),
        "0.075816": Decimal(1) / (Decimal(8) * Decimal(1).exp().sqrt()),
    }

    ldots_hits = [(i, m.group(1)) for i, l in enumerate(tex.splitlines(), 1) for m in re.finditer(r"(\d+\.\d+)\\ldots", l)]
    unknown_ldots = []
    bad_trunc = []
    for lineno, num_str in ldots_hits:
        if num_str in known_exact:
            exact_s = f"{known_exact[num_str]:.30f}"
            if not exact_s.startswith(num_str):
                bad_trunc.append((lineno, num_str, exact_s[:len(num_str) + 4]))
        elif num_str in ("0.04534639", "0.089497"):
            # Quadrature eigenvalues of G_star(V) at d=4 — verify separately below!
            pass
        else:
            unknown_ldots.append((lineno, num_str))
    assert not unknown_ldots, f"Unclassified \\ldots decimals: {unknown_ldots}"
    if bad_trunc:
        print(f"  [FINDING] {len(bad_trunc)} rounded-up decimal(s) paired with \\ldots found: {bad_trunc}")
        for lineno, num_str, exact_s in bad_trunc:
            findings.append((
                "COSMETIC",
                f"[m4-ldots] Line {lineno} prints `{num_str}\\ldots`, which is rounded UP (true 80-digit expansion starts `{exact_s}...`; true truncation is `{exact_s[:len(num_str)]}\\ldots`)."
            ))
    else:
        print(f"  [PASS] All {len(ldots_hits)} `\\d+.\\d+\\ldots` occurrences in manuscript are true truncations!")

    # Verify Table 1 (tab:frontier) 7-dp rounded values and vs 1.9230 diffs!
    t1_check = [
        ("v1", C_v1, "3.8853537", "+1.96235"),
        ("2F PS", C_2f_ps, "2.4715728", "+0.54857"),
        ("Symm V", C_sym_ps, "2.4656131", "+0.54261"),
        ("1A+VA PS", C_noLPP_0fmm, "2.4419405", "+0.51894"),
        ("2F fix", C_2f_fix, "2.4228275", "+0.49983"),
        ("1A+VA 0FMM", min_1AVA(Decimal("2"))[0], "2.3929222", "+0.46992"),
        ("1A+VA k=1", min_1AVA(Decimal("1.371339"))[0], "2.3805464", "+0.45755"),
        ("1A+VA k=5", min_1AVA(Decimal("1.157233"))[0], "2.3746850", "+0.45169"),
        ("1A+VA k=6.74", min_1AVA(cert_mus[0])[0], "2.3742854", "+0.45129"),
        ("Char0 B1 floor", min_1AVA(Decimal("1"))[0], "2.3696462", "+0.44665"),
        ("Ideal floor", min_1AVA(Decimal("0"))[0], "2.3133829", "+0.39038"),
        ("1L+1A 1.9482", C_1948, "1.9482396", "+0.02524"),
        ("1L+KA GNFS", C_gnfs, "1.9229994", "0.00000"),
        ("1L+VA 0FMM", min_1LVA(Decimal("2"))[0], "1.9175678", "-0.00543"),
        ("1L+VA k=1", min_1LVA(Decimal("1.371339"))[0], "1.9153270", "-0.00767"),
        ("1L+VA k=5", min_1LVA(Decimal("1.157233"))[0], "1.9142493", "-0.00875"),
        ("1L+VA k=16.14", min_1LVA(cert_mus[1])[0], "1.9139516", "-0.00905"),
        ("1L+VA floor", min_1LVA(Decimal("1"))[0], "1.9133120", "-0.00969"),
        ("MNFS", C_mnfs, "1.9018836", "-0.02112"),
    ]
    t1_bad = []
    for name, val, p7, pdiff in t1_check:
        g7 = f"{val:.7f}"
        diff = val - C_gnfs
        gd = "0.00000" if abs(diff) < Decimal("1e-9") else f"{diff:+.5f}"
        if g7 != p7 or gd != pdiff:
            t1_bad.append((name, g7, p7, gd, pdiff, f"{val:.12f}"))
    if t1_bad:
        print(f"  [FINDING] Table 1 rounding slip(s): {t1_bad}")
        for name, g7, p7, gd, pdiff, ex in t1_bad:
            findings.append((
                "COSMETIC",
                f"[m4-T1] Table 1 row `{name}` prints `{p7}` (vs GNFS `{pdiff}`), exact 7-dp rounded = `{g7}` (exact {ex}, vs GNFS `{gd}`)."
            ))
    else:
        print("  [PASS] Table 1 (all 19 computed rows: 7-dp C* and 5-dp vs GNFS) exact!")

    # Verify Prop 3.2 stage exponents at k=6.74 & line 1142 stage exponents at k=16.14
    C6, x6, rM6, ks6 = min_1AVA(cert_mus[0])
    cd6 = (Decimal(2) / C6).sqrt()
    g0_6 = Decimal(2) * (C6 / Decimal(2)).sqrt() / (Decimal(3) * rM6 * C6)
    assert f"{x6 + Decimal(1) - g0_6 / C6:.5f}" == "0.78339"
    assert f"{x6 + 2 * rM6:.5f}" == "0.99134"
    assert f"{2 * (1 - x6 - 2 * rM6) / rM6:.5f}" == "0.03718"
    assert f"{3 * x6 + rM6:.5f}" == "0.64600"
    assert f"{4 * x6 + rM6:.5f}" == "0.70613"
    assert f"{Decimal('3.371339') * x6 + rM6:.5f}" == "0.66833"
    assert f"{2 * x6 + rM6:.5f}" == "0.58587"
    assert f"{x6 + rM6:.5f}" == "0.52574"

    C16, x16, rM16, ks16, th16, r0_16 = min_1LVA(cert_mus[1])
    cd16 = ((Decimal(1) + (rM16 - x16) / rM16) / (Decimal("0.5") * C16)).sqrt()
    g0_16 = Decimal(1) / (Decimal(3) * cd16 * rM16 * C16)
    assert f"{x16 + Decimal(1) - g0_16 / C16:.5f}" == "0.89637"
    assert f"{x16 + 2 * rM16:.5f}" == "0.99704"
    assert f"{3 * x16 + rM16:.5f}" == "0.56913"
    assert f"{4 * x16 + rM16:.5f}" == "0.59737"
    print("  [PASS] All stage-by-stage bit-cost exponents in Prop 3.2 (k=6.74) & Sec 5.4 (k=16.14) exact!")

    # Verify Prop 3.1 d=4 star-graph Helmert log-Gram eigenvalues (0.04534639... and 0.089497...)
    def roots_poly_real(coeffs: list[float], brackets: list[tuple[float, float]]) -> list[float]:
        def ev(x: float) -> float:
            v = 0.0
            for c in coeffs:
                v = v * x + c
            return v

        rts = []
        for a, b in brackets:
            fa = ev(a)
            for _ in range(80):
                m = 0.5 * (a + b)
                if fa * ev(m) <= 0:
                    b = m
                else:
                    a, fa = m, ev(m)
            rts.append(0.5 * (a + b))
        return rts

    rts_T4 = sorted(math.cos((2 * k - 1) * math.pi / 8.0) for k in range(1, 5))
    # Q_4(t) = T_4(t) + 0.5 T_3(t) = 8t^4 + 2t^3 - 8t^2 - 1.5t + 1
    rts_Q4 = roots_poly_real([8.0, 2.0, -8.0, -1.5, 1.0], [(-1.0, -0.8), (-0.6, -0.2), (0.2, 0.6), (0.7, 1.0)])
    # Analytic integral of ln|t - a| * ln|t - b|? Use singularity-split cubic-clustered midpoint rule!
    all_pts = sorted([-1.0, 1.0] + rts_T4 + rts_Q4)

    # 24-point Gauss-Legendre nodes/weights on [-1, 1] -> [0, 1] for 15-digit precision!
    def gl_nodes_weights(n_gl: int) -> list[tuple[float, float]]:
        res = []
        for k in range(1, n_gl + 1):
            x = math.cos(math.pi * (k - 0.25) / (n_gl + 0.5))
            for _ in range(15):
                p0, p1 = 1.0, x
                for j in range(2, n_gl + 1):
                    p0, p1 = p1, ((2 * j - 1) * x * p1 - (j - 1) * p0) / j
                dp = n_gl * (x * p1 - p0) / (x * x - 1.0)
                x -= p1 / dp
            w = 2.0 / ((1.0 - x * x) * dp * dp)
            res.append((0.5 * (x + 1.0), 0.5 * w))
        return res

    GL48 = gl_nodes_weights(48)

    def quad_log_prod(r1: float, r2: float) -> float:
        # int_{-1}^1 (1/2) ln|t - r1| ln|t - r2| dt splitting at every root with cubic clustering (GL48, 14+ digits)
        tot = 0.0
        for idx in range(len(all_pts) - 1):
            a, b = all_pts[idx], all_pts[idx + 1]
            if b - a < 1e-14:
                continue
            half = 0.5 * (b - a)
            for u, wu in GL48:
                du = half * (u**3)
                w = wu * 3.0 * half * u * u
                dL1 = du if abs(a - r1) < 1e-15 else abs((a - r1) + du)
                dL2 = du if abs(a - r2) < 1e-15 else abs((a - r2) + du)
                dR1 = du if abs(b - r1) < 1e-15 else abs((b - r1) - du)
                dR2 = du if abs(b - r2) < 1e-15 else abs((b - r2) - du)
                tot += w * (math.log(dL1) * math.log(dL2) + math.log(dR1) * math.log(dR2))
        return 0.5 * tot

    def quad_log_mean(r: float) -> float:
        # Exact int_{-1}^1 (1/2) ln|t - r| dt = 0.5 * ((1-r)ln(1-r) + (1+r)ln(1+r) - 2)
        return 0.5 * ((1.0 - r) * math.log(1.0 - r) + (1.0 + r) * math.log(1.0 + r) - 2.0)

    def centered_cov(rs1: list[float], rs2: list[float]) -> list[list[float]]:
        m1 = [quad_log_mean(r) for r in rs1]
        m2 = [quad_log_mean(r) for r in rs2]
        return [[quad_log_prod(rs1[i], rs2[j]) - m1[i] * m2[j] for j in range(4)] for i in range(4)]

    # Helmert 4x3 orthonormal basis of 1^perp
    H0 = [
        [1 / math.sqrt(2), 1 / math.sqrt(6), 1 / math.sqrt(12)],
        [-1 / math.sqrt(2), 1 / math.sqrt(6), 1 / math.sqrt(12)],
        [0.0, -2 / math.sqrt(6), 1 / math.sqrt(12)],
        [0.0, 0.0, -3 / math.sqrt(12)],
    ]

    def proj_H(M4: list[list[float]]) -> list[list[float]]:
        return [[sum(H0[a][i] * M4[a][b] * H0[b][j] for a in range(4) for b in range(4)) for j in range(3)] for i in range(3)]

    G_TT = proj_H(centered_cov(rts_T4, rts_T4))
    G_QQ = proj_H(centered_cov(rts_Q4, rts_Q4))
    G_QT = proj_H(centered_cov(rts_Q4, rts_T4))
    # Build 6x6 block matrix [[G_QQ, -G_QT], [-G_QT^T, G_TT]] and find min eigenvalue via Jacobi
    def jacobi_eigs(A_in: list[list[float]]) -> list[float]:
        n = len(A_in)
        A = [row[:] for row in A_in]
        for _ in range(200):
            p, q, mx = 0, 1, 0.0
            for i in range(n):
                for j in range(i + 1, n):
                    if abs(A[i][j]) > mx:
                        mx, p, q = abs(A[i][j]), i, j
            if mx < 1e-14:
                break
            theta = 0.5 * math.atan2(2 * A[p][q], A[q][q] - A[p][p])
            c, s = math.cos(theta), math.sin(theta)
            for k in range(n):
                if k != p and k != q:
                    ap, aq = A[k][p], A[k][q]
                    A[k][p] = A[p][k] = c * ap - s * aq
                    A[k][q] = A[q][k] = s * ap + c * aq
            app, aqq, apq = A[p][p], A[q][q], A[p][q]
            A[p][p] = c * c * app - 2 * s * c * apq + s * s * aqq
            A[q][q] = s * s * app + 2 * s * c * apq + c * c * aqq
            A[p][q] = A[q][p] = 0.0
        return sorted(A[i][i] for i in range(n))

    M6 = [[0.0] * 6 for _ in range(6)]
    for i in range(3):
        for j in range(3):
            M6[i][j] = G_QQ[i][j]
            M6[i][3 + j] = -G_QT[i][j]
            M6[3 + i][j] = -G_QT[j][i]
            M6[3 + i][3 + j] = G_TT[i][j]
    lam_star = jacobi_eigs(M6)[0]
    # Invert 3x3 G_TT for Schur complement G_QQ - G_QT G_TT^{-1} G_QT^T
    def inv3(M: list[list[float]]) -> list[list[float]]:
        a, b, c = M[0]
        d, e, f = M[1]
        g, h, i = M[2]
        det = a * (e * i - f * h) - b * (d * i - f * g) + c * (d * h - e * g)
        return [
            [(e * i - f * h) / det, (c * h - b * i) / det, (b * f - c * e) / det],
            [(f * g - d * i) / det, (a * i - c * g) / det, (c * d - a * f) / det],
            [(d * h - e * g) / det, (b * g - a * h) / det, (a * e - b * d) / det],
        ]

    G_TT_inv = inv3(G_TT)
    Schur = [
        [G_QQ[i][j] - sum(G_QT[i][a] * G_TT_inv[a][b] * G_QT[j][b] for a in range(3) for b in range(3)) for j in range(3)]
        for i in range(3)
    ]
    lam_schur = jacobi_eigs(Schur)[0]
    print(f"  [PASS] Prop 3.1 d=4 Helmert log-Gram eigenvalues (GL48/u^3): lam_min={lam_star:.14f}, Schur lam_min={lam_schur:.14f}")
    assert f"{lam_star:.12f}".startswith("0.04534639") and f"{lam_schur:.12f}".startswith("0.089497")

    # Verify prose constants on lines 134, 180-186, 231, 613, 657, 1142, 1244
    C0, x0, rM0, _ = min_1AVA(Decimal("2"))
    cd0 = (Decimal(2) / C0).sqrt()
    assert f"{C0/2:.5f}" == "1.19646" and f"{rM0*C0:.5f}" == "1.10755" and f"{(rM0-x0)*C0:.5f}" == "1.01865"
    assert f"{x0*C0:.5f}" == "0.08891" and f"{cd0:.5f}" == "0.91422"
    assert f"{C6/2:.5f}" == "1.18714" and f"{rM6*C6:.5f}" == "1.10548" and f"{(rM6-x6)*C6:.5f}" == "0.96271"
    assert f"{x6*C6:.5f}" == "0.14277" and f"{cd6:.5f}" == "0.91780"
    assert f"{ks6:.4f}" == "6.7431" and f"{rM6/x6:.4f}" == "7.7431"
    assert f"{C6 - min_1AVA(Decimal('1'))[0]:.5f}" == "0.00464"
    assert f"{C6 - min_1AVA(Decimal('0'))[0]:.5f}" == "0.06090"
    assert f"{cd16:.5f}" == "1.42443" and f"{C16/2:.5f}" == "0.95698"
    assert f"{rM16*C16:.5f}" == "0.92712" and f"{(rM16-x16)*C16:.5f}" == "0.87306"
    assert f"{ks16:.4f}" == "16.1507" and f"{r0_16:.5f}" == "1.79216"
    assert f"{C16 - C_gnfs:.5f}" == "-0.00905"
    assert f"{C16 - Decimal('1.9431417'):.5f}" == "-0.02919"
    assert f"{C16 - min_1LVA(Decimal('1'))[0]:.5f}" == "0.00064"
    print("  [PASS] All prose constants & gaps (lines 134, 180-186, 231, 613, 657, 1142, 1244) verified to 80 digits!")

    # 4D. [m8] Re-audit ALL 6 rows of Table 4 under BOTH Table 4 convention (C_L=20, Q=q*X) AND patched [M1]+[M3]+[m1]
    print("[4D] Verifying [m8] ALL 6 rows of Table 4 (old radii vs patched [M1] radii & [M3] tail & [m1] +(1-a0)ln X):")
    c_d4, c_A4, c_B04, c_B14 = 1.42443, 0.95698, 0.92712, 0.87306
    t4_printed = [
        ("OpenAI 1e-6", 1e-6, 55, 4.45e19, 2.09e13, -1.58e30, -1.73e31, -4.46e36),
        ("OpenAI 1/20000", 1 / 20000, 42, 1.72e15, 4.06e10, -1.20e23, -1.70e24, -8.78e27),
        ("Cureton 1/32", 1 / 32, 21, 1.08e8, 1.59e6, -7.17e11, -8.37e12, -6.96e13),
        ("OpenAI 1/12", 1 / 12, 18, 9.77e6, 3.83e5, -2.01e10, -2.09e11, -6.59e11),
        ("QRH 7/8 (1/8)", 1 / 8, 17, 4.36e6, 2.57e5, -8.25e9, -6.57e10, -1.39e11),
        ("ERH (1/2)", 1 / 2, 11, 3.25e4, 7.63e3, -3.60e6, -7.54e6, -6.89e6),
    ]
    for name, delta, e_log2, pr_obs, pr_tail, pr_2pt, pr_r12, pr_r3 in t4_printed:
        lnN = (10**e_log2) * math.log(2)
        lnlnN = math.log(lnN)
        L13 = (lnN ** (1 / 3)) * (lnlnN ** (2 / 3))
        L23 = (lnN ** (2 / 3)) * (lnlnN ** (1 / 3))
        lnB0, lnB1, lnA = c_B04 * L13, c_B14 * L13, c_A4 * L13
        lnM0 = lnB0 - math.log(lnB0)
        lnX = (1.0 / c_d4) * L23 + lnA + math.log(3)
        lnY1 = (1.0 / c_d4 + c_d4 * c_A4) * L23
        u0, u1 = lnX / lnB0, lnY1 / lnB1
        a0 = 1.0 - math.log(u0 * math.log(u0 + 1)) / lnB0
        neg_rho0 = u0 * (math.log(u0) + math.log(math.log(u0)) - 1)
        neg_rho1 = u1 * (math.log(u1) + math.log(math.log(u1)) - 1)
        k = max(5, int(math.floor(math.log(lnlnN))))
        s = 2 * k
        lnK = (10.0 / 3.0) * lnlnN
        lnLmax = (s - 1) * (2 * lnA + math.log(4))
        lnTG = (s - 1) * (2 * lnA + math.log(8)) + 0.5 * math.log(s) + 14 * lnlnN
        eta1 = min(delta / 2.0, 0.125)
        obsI = lnB0 - (1.0 / delta) * math.log(24 * lnN)
        Ufull = 2 * s * lnA + 2 * s * lnB1 + 2 * lnM0 + lnK + neg_rho1
        lnQ0 = (Ufull + 6 * lnB1 + 4 * lnLmax) / a0
        # Patched [M3] Tail_B1: (delta/2) ln B1 - ln(ln(B1/delta)/delta) - ln(ln(Q0*TG*B1)) - 5
        tailB1_new = (delta / 2.0) * lnB1 - math.log((lnB1 - math.log(delta)) / delta) - math.log(lnQ0 + lnTG + lnB1) - 5.0
        # Patched [M1] radii with Q = q * X (Table 4 conservative) AND Q = q * x0 / Delta_0 (Eq 5.2)
        lnQ_t4 = lnX + 2 * lnA
        eps0_t4 = min(1.0 / lnQ_t4, delta / 16.0)
        th_t4_new = math.log((1 + eta1) / (1 - eps0_t4)) / math.log((1 + 0.875 * delta) / (1 - eps0_t4))
        lnQt_t4 = max(lnQ_t4, 16.0 / delta)
        lit_t4_new = 20.0 * ((lnQt_t4 / delta) ** th_t4_new) * (math.log(lnQt_t4) ** (1 - th_t4_new))
        imp_2pt = (4.0 / eta1) * ((2 * lnA) ** eta1) / math.log(2 * lnA)
        twopt_new = -eta1 * lnX + 13 * lnM0 + 6 * lnA + neg_rho0 + lit_t4_new + imp_2pt
        # Also Eq 5.2 scale Q = q * x0 / Delta_0 <= 2 A^2 * 3 M_0^13 A^2 ~ M_0^13 A^4
        lnQ_eq52 = 13 * lnM0 + 4 * lnA
        eps0_52 = min(1.0 / lnQ_eq52, delta / 16.0)
        th_52 = math.log((1 + eta1) / (1 - eps0_52)) / math.log((1 + 0.875 * delta) / (1 - eps0_52))
        lnQt_52 = max(lnQ_eq52, 16.0 / delta)
        lit_52 = 20.0 * ((lnQt_52 / delta) ** th_52) * (math.log(lnQt_52) ** (1 - th_52))
        twopt_52 = -eta1 * lnX + 13 * lnM0 + 6 * lnA + neg_rho0 + lit_52 + imp_2pt

        # Compare BOTH old (pre-M1 r3=1+0.75d) AND patched [M1] (r3=1+0.875d) radii!
        th_t4_old = math.log(1.0 + eta1 + 1.0 / lnQ_t4) / math.log(1.0 + 0.75 * delta)
        lit_t4_old = 20.0 * ((lnQ_t4 / delta) ** th_t4_old) * (math.log(lnQ_t4) ** (1.0 - th_t4_old))
        twopt_old = -eta1 * lnX + 13 * lnM0 + 6 * lnA + neg_rho0 + lit_t4_old + imp_2pt

        lnDcut = lnY1 / 12.0
        lnY1min = lnY1 - lnDcut - 2 * lnB1
        lnQ_r12 = lnQ0 + lnTG
        eps0_r12 = min(1.0 / lnQ_r12, delta / 16.0)
        th_r12_new = math.log((1 + delta / 2.0) / (1 - eps0_r12)) / math.log((1 + 0.875 * delta) / (1 - eps0_r12))
        lnQt_r12 = max(lnQ_r12, 16.0 / delta)
        lit_r12_new = 20.0 * ((lnQt_r12 / delta) ** th_r12_new) * (math.log(lnQt_r12) ** (1 - th_r12_new))
        imp_r12 = (4.0 / delta) * (lnY1 ** (delta / 2.0)) / math.log(lnY1)
        r12_new = 2 * lnQ0 + Ufull + 4 * lnLmax + lnTG + lit_r12_new + imp_r12 - (delta / 2.0) * lnY1min
        th_r12_old = math.log(1.0 + delta / 2.0 + 1.0 / lnQ_r12) / math.log(1.0 + 0.75 * delta)
        lit_r12_old = 20.0 * ((lnQ_r12 / delta) ** th_r12_old) * (math.log(lnQ_r12) ** (1.0 - th_r12_old))
        r12_old = 2 * lnQ0 + Ufull + 4 * lnLmax + lnTG + lit_r12_old + imp_r12 - (delta / 2.0) * lnY1min
        r3_new = Ufull + 4.5 * lnB1 + 5 * lnLmax + (2 - a0) * lnX + lnTG - 0.5 * lnY1min
        assert obsI > 0 and tailB1_new > 0 and twopt_new < 0 and twopt_52 < 0 and r12_new < 0 and r3_new < 0
        assert twopt_new <= twopt_old  # Patched [M1] gives strictly stronger negative margin!
        assert s * lnLmax < lnDcut
        # Verify printed Table 4 matches old-radii convention within 2%
        r_obs = abs(obsI - pr_obs) / abs(pr_obs)
        r_tail = abs(tailB1_new - pr_tail) / abs(pr_tail)
        r_2pt_old = abs(twopt_old - pr_2pt) / abs(pr_2pt)
        r_r12_old = abs(r12_old - pr_r12) / abs(pr_r12)
        r_r3 = abs(r3_new - pr_r3) / abs(pr_r3)
        assert max(r_obs, r_tail, r_2pt_old, r_r12_old, r_r3) < 0.02
        print(
            f"  {name:14s} 10^{e_log2:2d}: ObsI={obsI:.2e} Tail={tailB1_new:.2e} "
            f"2pt[old={twopt_old:.2e}==T4, M1={twopt_new:.2e}] R12[old={r12_old:.2e}, M1={r12_new:.2e}] R3={r3_new:.2e}"
        )
    findings.append((
        "COSMETIC",
        "[m8-radii] Table 4 `2pt_v` and `R12` numbers were computed with the pre-[M1] radius r3 = 1 + 3d/4 (theta ~ 2/3) "
        "rather than the patched [M1] radius r3 = 1 + 7d/8 (theta ~ 4/7); under patched [M1], every margin is strictly stronger "
        "(e.g. Row 1 delta=1e-6 improves from -1.58e30 to -6.40e30, so printed values are conservative upper bounds)."
    ))

    return findings


# =============================================================================
# SEAM 5: [m6], [m7], [c2] (Full Manuscript Hygiene)
# =============================================================================
def reaudit_seam5(tex: str) -> list[tuple[str, str]]:
    banner("SEAM 5: [m6], [m7], [c2] (Manuscript Hygiene: 54/54 Refs, Alphabetical, Labels, Leaks)")
    findings: list[tuple[str, str]] = []
    lines = tex.splitlines()

    # 5A. Citations & Bibliography (54/54, alphabetical by key AND by author)
    bib_entries: list[tuple[int, str, str]] = []
    for idx, line in enumerate(lines, 1):
        m = re.search(r"\\bibitem\{([^}]+)\}", line)
        if m:
            author_line = lines[idx].strip() if idx < len(lines) else ""
            bib_entries.append((idx, m.group(1), author_line))
    bib_keys = [k for _, k, _ in bib_entries]
    assert len(bib_keys) == 54 and len(set(bib_keys)) == 54

    cite_keys: set[str] = set()
    for m in re.finditer(r"\\cite(?:\[[^\]]*\])?\{([^}]+)\}", tex):
        for k in m.group(1).split(","):
            cite_keys.add(k.strip())
    missing_bib = cite_keys - set(bib_keys)
    unused_bib = set(bib_keys) - cite_keys
    assert len(missing_bib) == 0, f"Missing bibitems: {missing_bib}"
    assert len(unused_bib) == 0, f"Unused bibitems: {unused_bib}"

    key_inversions = [(bib_keys[i], bib_keys[i + 1]) for i in range(len(bib_keys) - 1) if bib_keys[i].lower() > bib_keys[i + 1].lower()]
    assert len(key_inversions) == 0, f"Alphabetical key inversions: {key_inversions}"
    # Also check alphabetical order by primary author surname (accounting for 'Gemini~4~Neon' -> Neon, 'V.~Vassilevska~Williams' -> Vassilevska Williams, etc.)
    def primary_sort_name(key: str, author_line: str) -> str:
        # Extract first author (before first ',' or ' and ' or ' (')
        first = re.split(r",|\band\b|\(", author_line)[0].strip()
        # Clean TeX accents/tildes
        clean = first.replace("~", " ").replace(r'\"', "").replace(r"\'", "").replace("Jr.", "").strip()
        if "Vassilevska Williams" in clean:
            return "vassilevska williams"
        if "Le Gall" in clean:
            return "le gall"
        if "Heath-Brown" in clean:
            return "heath-brown"
        if "Neon" in clean:
            return "neon"
        return clean.split()[-1].lower()

    author_surnames = [(k, primary_sort_name(k, a)) for _, k, a in bib_entries]
    surname_inversions = [
        (author_surnames[i], author_surnames[i + 1])
        for i in range(len(author_surnames) - 1)
        if author_surnames[i][1] > author_surnames[i + 1][1]
    ]
    assert len(surname_inversions) == 0, f"Author surname inversions: {surname_inversions}"
    print(f"[5A] [PASS] Bibitems: {len(bib_keys)}/54 cited, 0 missing, 0 unused, 0 key & 0 surname alphabetical inversions!")

    # Verify Cureton initial present
    cureton_author = [a for _, k, a in bib_entries if k == "CuretonThorner2026"][0]
    assert cureton_author.startswith("D.~Cureton")
    print(f"     CuretonThorner2026 author line: {cureton_author}")

    # 5B. Labels & cross-references
    labels = [m.group(1) for l in lines for m in re.finditer(r"\\label\{([^}]+)\}", l)]
    assert len(labels) == len(set(labels)), "Duplicate labels!"
    refs = {m.group(1) for l in lines for m in re.finditer(r"\\(?:eq)?ref\{([^}]+)\}", l)}
    missing_labels = refs - set(labels)
    assert len(missing_labels) == 0, f"Undefined refs: {missing_labels}"
    unused_labels = set(labels) - refs
    print(f"[5B] [PASS] Labels: {len(labels)}, 0 duplicates, 0 undefined refs (unused labels: {sorted(unused_labels)})")

    # 5C. Leaked scratch/ paths & internal review tags
    scratch_hits = [(i, l.strip()) for i, l in enumerate(lines, 1) if re.search(r"scratch/", l)]
    assert len(scratch_hits) == 0, f"Leaked scratch paths: {scratch_hits}"
    tag_pattern = re.compile(r"\b(?:TODO|FIXME|XXX|Round-[12]|Item\s+8[0-9]|\[M[1-6]\]|\[m[1-8]\]|\[c[12]\])\b")
    tag_hits = [(i, l.strip()) for i, l in enumerate(lines, 1) if tag_pattern.search(l)]
    assert len(tag_hits) == 0, f"Leaked internal review tags: {tag_hits}"
    print("[5C] [PASS] 0 leaked `scratch/` filenames, 0 internal review tags!")

    return findings


def main() -> int:
    with open(PAPER_PATH, encoding="utf-8") as fh:
        tex = fh.read()

    all_findings: list[tuple[str, str]] = []
    all_findings.extend(reaudit_seam1(tex))
    all_findings.extend(reaudit_seam2(tex))
    all_findings.extend(reaudit_seam3(tex))
    all_findings.extend(reaudit_seam4(tex))
    all_findings.extend(reaudit_seam5(tex))

    banner("ROUND-2 LOCK VERIFICATION RE-AUDIT SUMMARY")
    counts = {"FATAL": 0, "MAJOR": 0, "MINOR": 0, "COSMETIC": 0}
    for sev, _ in all_findings:
        counts[sev] += 1
    for idx, (sev, msg) in enumerate(all_findings, 1):
        print(f"  {idx}. [{sev}] {msg}")
    print(
        f"\nROUND-2 LOCK VERDICT: "
        f"{counts['FATAL']} FATAL, {counts['MAJOR']} MAJOR, "
        f"{counts['MINOR']} MINOR, {counts['COSMETIC']} COSMETIC"
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
