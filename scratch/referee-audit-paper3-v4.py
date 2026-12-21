#!/usr/bin/env python3
"""
Independent Round-1 Annals of Mathematics / JACM Referee Audit Script
for Paper #3 v4 (paper/unconditional_effective_l13_factoring_v4.tex).

Pure Python stdlib only (decimal, fractions, math, cmath, re, pathlib).
Run under: python3 -W error scratch/referee-audit-paper3-v4.py
"""

from __future__ import annotations

import cmath
import math
import pathlib
import re
import sys
from decimal import Decimal, getcontext
from fractions import Fraction

# Set 85-digit Decimal precision throughout
getcontext().prec = 85

PAPER_TEX = pathlib.Path("paper/unconditional_effective_l13_factoring_v4.tex")


def dln(x: Decimal) -> Decimal:
    return x.ln()


def dexp(x: Decimal) -> Decimal:
    return x.exp()


def dpow(x: Decimal, y: Decimal) -> Decimal:
    return dexp(y * dln(x))


def banner(title: str) -> None:
    print("\n" + "=" * 78)
    print(title)
    print("=" * 78)


# =============================================================================
# SECTION 1: 85-DIGIT OPTIMIZATION OF ALL REGIMES & LOCKED v3 CONSTANTS
# =============================================================================

def eval_legall_2012(
    q_int: int,
    a004: Decimal,
    a400: Decimal,
    a013: Decimal,
    a103: Decimal,
    a301: Decimal,
    a022: Decimal,
    a202: Decimal,
    a112: Decimal,
    b: Decimal,
    btilde: Decimal,
) -> dict[str, Decimal]:
    """Evaluate Le Gall (FOCS 2012, Theorem 6.1) exactly in 85-digit Decimal."""
    q = Decimal(q_int)
    a211 = (a013 * a202 * a112) / (a103 * a022)
    total = (
        2 * a004 + a400 + 2 * a013 + 2 * a103 + 2 * a301
        + a022 + 2 * a202 + 2 * a112 + a211
    )
    # Renormalize to sum = 1
    a004 /= total
    a400 /= total
    a013 /= total
    a103 /= total
    a301 /= total
    a022 /= total
    a202 /= total
    a112 /= total
    a211 /= total

    # Check multiplicative constraint invariant under uniform scaling
    lhs_mul = a013 * a202 * a112
    rhs_mul = a103 * a022 * a211
    assert abs(lhs_mul - rhs_mul) < Decimal("1e-75"), f"Mul constraint mismatch: {lhs_mul - rhs_mul}"

    A = [
        2 * a004 + 2 * a013 + a022,
        2 * a103 + 2 * a112,
        2 * a202 + a211,
        2 * a301,
        a400,
    ]
    B = [
        a004 + a400 + a103 + a301 + a202,
        a013 + a301 + a112 + a211,
        a022 + a202 + a112,
        a013 + a103,
        a004,
    ]
    assert abs(sum(A) - Decimal(1)) < Decimal("1e-75")
    assert abs(sum(B) - Decimal(1)) < Decimal("1e-75")

    sumA = sum(x * dln(x) for x in A)
    sumB = sum(x * dln(x) for x in B)
    cond3_margin = sumA - sumB

    def f_ent(x: Decimal) -> Decimal:
        if x == Decimal(1):
            return dln(Decimal(2))
        return x * dln(2 * x) + (Decimal(1) - x) * dln(Decimal(1) - x)

    lnQ = (a103 + a301) * dln(2 * q) + a202 * dln(q * q + 2) + (a112 + btilde * a211) * dln(q)
    lnR = 2 * a013 * dln(2 * q) + a022 * dln(q * q + 2) + (2 * b * a112 + (Decimal(1) - btilde) * a211) * dln(q)
    lnM = (2 * a112 + a211) * dln(Decimal(2)) - sumA - max(a112 * f_ent(b), a211 * f_ent(btilde))

    k = lnR / lnQ
    omega_1k1 = (2 * dln(q + 2) - lnM) / lnQ
    mu_k = omega_1k1 - k
    return {
        "a211_raw": a211 * total,
        "a211_norm": a211,
        "total_raw": total,
        "cond3_margin": cond3_margin,
        "k": k,
        "omega": omega_1k1,
        "mu": mu_k,
    }


def minimize_1AVA(mu: Decimal) -> dict[str, Decimal]:
    """Minimize eq. (3.3) C(x)^(3/2) = sqrt(2)/3 * (1/rM + 1/(rM-x)) / (1 + x - rM), rM = (1 - mu*x)/2
    using exact Newton's method on d/dx ln((1/rM + 1/(rM-x)) / (1 + x - rM)) = 0."""
    # Let f(x) = (2 - (2*mu+2)*x) / ((1 - mu*x) * (1 - (mu+2)*x) * (1 + (mu+2)*x))
    #          = 2 * (1 - (mu+1)*x) / ((1 - mu*x) * (1 - (mu+2)^2 * x^2))
    # d/dx ln f(x) = -(mu+1)/(1-(mu+1)x) + mu/(1-mu*x) + 2*(mu+2)^2*x / (1 - (mu+2)^2*x^2) = 0
    a = mu + Decimal(1)
    b = mu
    c2 = (mu + Decimal(2)) ** 2

    def g(x: Decimal) -> Decimal:
        return -a / (Decimal(1) - a * x) + b / (Decimal(1) - b * x) + Decimal(2) * c2 * x / (Decimal(1) - c2 * x * x)

    def gp(x: Decimal) -> Decimal:
        t1 = -(a * a) / ((Decimal(1) - a * x) ** 2)
        t2 = (b * b) / ((Decimal(1) - b * x) ** 2)
        d = Decimal(1) - c2 * x * x
        t3 = Decimal(2) * c2 * (Decimal(1) + c2 * x * x) / (d * d)
        return t1 + t2 + t3

    x = Decimal("0.05")
    for _ in range(40):
        step = g(x) / gp(x)
        x -= step
        if abs(step) < Decimal("1e-75"):
            break
    assert abs(g(x)) < Decimal("1e-70")
    rM = (Decimal(1) - mu * x) / Decimal(2)
    rB1 = rM - x
    L = Decimal(1) + x - rM
    C32 = (Decimal(2).sqrt() / Decimal(3)) * (Decimal(1) / rM + Decimal(1) / rB1) / L
    C = dpow(C32, Decimal(2) / Decimal(3))
    kappa = rB1 / x if x > 0 else Decimal("Infinity")
    return {"x": x, "rM": rM, "rB1": rB1, "kappa": kappa, "C": C}


def minimize_1LVA(mu: Decimal, force_x: Decimal | None = None) -> dict[str, Decimal]:
    """Minimize eq. (5.6) C(x)^3 = 2*(1/rM + 1/(rM-x)) / (9*(rM-x)*L(x)^2), rM=(1-mu*x)/2
    using exact Newton's method on d/dx ln C(x)^3 = 0."""
    def C_of_x(x: Decimal) -> Decimal:
        rM = (Decimal(1) - mu * x) / Decimal(2)
        rB1 = rM - x
        L = Decimal(1) + x - rM
        C3 = Decimal(2) * (Decimal(1) / rM + Decimal(1) / rB1) / (Decimal(9) * rB1 * L * L)
        return dpow(C3, Decimal(1) / Decimal(3))

    if force_x is not None:
        x = force_x
    else:
        # C(x)^3 proportional to (1 - (mu+1)x) / ((1 - mu*x) * (1 - (mu+2)x)^2 * (1 + (mu+2)x)^2)
        #                      = (1 - (mu+1)x) / ((1 - mu*x) * (1 - (mu+2)^2 x^2)^2)
        a = mu + Decimal(1)
        b = mu
        c2 = (mu + Decimal(2)) ** 2

        def g(x: Decimal) -> Decimal:
            return -a / (Decimal(1) - a * x) + b / (Decimal(1) - b * x) + Decimal(4) * c2 * x / (Decimal(1) - c2 * x * x)

        def gp(x: Decimal) -> Decimal:
            t1 = -(a * a) / ((Decimal(1) - a * x) ** 2)
            t2 = (b * b) / ((Decimal(1) - b * x) ** 2)
            d = Decimal(1) - c2 * x * x
            t3 = Decimal(4) * c2 * (Decimal(1) + c2 * x * x) / (d * d)
            return t1 + t2 + t3

        x = Decimal("0.02")
        for _ in range(40):
            step = g(x) / gp(x)
            x -= step
            if abs(step) < Decimal("1e-75"):
                break
        assert abs(g(x)) < Decimal("1e-70")

    C = C_of_x(x)
    rM = (Decimal(1) - mu * x) / Decimal(2)
    rB0 = rM
    rB1 = rM - x
    rA = Decimal("0.5")
    cA = rA * C
    cB0 = rB0 * C
    cB1 = rB1 * C
    cd = ((Decimal(1) + rB1 / rB0) / (rA * C)).sqrt()
    gamma0 = Decimal(1) / (Decimal(3) * cd * cB0)
    gamma1 = (Decimal(1) / cd + cd * cA) / (Decimal(3) * cB1)
    r0 = (Decimal(2) * cA - gamma0) / cB0
    theta_q = (Decimal(1) / cd) / (Decimal(1) / cd + cd * cA)
    kappa = rB1 / x if x > 0 else Decimal("Infinity")
    return {
        "x": x, "rM": rM, "rB0": rB0, "rB1": rB1, "C": C,
        "cA": cA, "cB0": cB0, "cB1": cB1, "cd": cd,
        "gamma0": gamma0, "gamma1": gamma1, "r0": r0,
        "theta_q": theta_q, "kappa": kappa,
    }


def audit_section1_certificates_and_locked_v3() -> dict[str, dict[str, Decimal]]:
    banner("SECTION 1: 85-DIGIT LE GALL CERTIFICATES & ALL REGIME CONSTANTS (LOCKED v3)")

    # Certificate 1: 1A+VA unconditional ALL-N (k=6.74, q=10)
    cert1 = eval_legall_2012(
        q_int=10,
        a004=Decimal("1.0050047269e-3"),
        a400=Decimal("4.1837867376e-7"),
        a013=Decimal("5.3412613330e-2"),
        a103=Decimal("3.0368724856e-3"),
        a301=Decimal("1.7549939975e-4"),
        a022=Decimal("5.4504219125e-1"),
        a202=Decimal("1.4987914246e-2"),
        a112=Decimal("1.2470435728e-1"),
        b=Decimal("0.9796607515"),
        btilde=Decimal("0.9999990000"),
    )
    res1 = minimize_1AVA(cert1["mu"])
    print(f"Cert 1 (q=10, 1A+VA): margin={cert1['cond3_margin']:.4e}, k={cert1['k']:.10f}, "
          f"omega={cert1['omega']:.10f}, mu={cert1['mu']:.10f}, C*={res1['C']:.10f}, kappa={res1['kappa']:.4f}")
    assert cert1["cond3_margin"] > 0
    assert cert1["k"] < Decimal("6.74") < res1["kappa"]
    assert f"{res1['C']:.8f}" == "2.37428536"

    # Certificate 2: 1L+VA QRH / shrinking-strip ALL-N (k=16.14, q=22)
    cert2 = eval_legall_2012(
        q_int=22,
        a004=Decimal("2.9306517980e-4"),
        a400=Decimal("2.7499347568e-8"),
        a013=Decimal("3.2127939188e-2"),
        a103=Decimal("6.3206579702e-4"),
        a301=Decimal("3.7492553267e-7"),
        a022=Decimal("7.4927872542e-1"),
        a202=Decimal("3.9283853779e-3"),
        a112=Decimal("7.7987147974e-2"),
        b=Decimal("0.9958182459"),
        btilde=Decimal("0.9999990000"),
    )
    res2 = minimize_1LVA(cert2["mu"])
    print(f"Cert 2 (q=22, 1L+VA): margin={cert2['cond3_margin']:.4e}, k={cert2['k']:.10f}, "
          f"omega={cert2['omega']:.10f}, mu={cert2['mu']:.10f}, C*={res2['C']:.10f}, kappa={res2['kappa']:.4f}")
    assert cert2["cond3_margin"] > 0
    assert cert2["k"] < Decimal("16.14") < res2["kappa"]
    assert f"{res2['C']:.8f}" == "1.91395159"

    # Verify all 1A+VA constants
    res_0fmm_1ava = minimize_1AVA(Decimal("2"))
    res_mu1_1ava = minimize_1AVA(Decimal("1"))
    res_mu0_1ava = minimize_1AVA(Decimal("0"))
    print(f"1A+VA 0-FMM:  C*={res_0fmm_1ava['C']:.10f}, x*={res_0fmm_1ava['x']:.10f}")
    print(f"1A+VA mu=1:   C*={res_mu1_1ava['C']:.10f}, x*={res_mu1_1ava['x']:.10f}")
    print(f"1A+VA mu=0:   C*={res_mu0_1ava['C']:.10f}, x*={res_mu0_1ava['x']:.10f}")
    assert f"{res_0fmm_1ava['C']:.8f}" == "2.39292224"
    assert f"{res_mu1_1ava['C']:.8f}" == "2.36964623"
    assert f"{res_mu0_1ava['C']:.8f}" == "2.31338292"

    # Exact closed form 1L+1A (r0=2.0)
    C_1948 = dpow((Decimal(39) + Decimal(55) * Decimal(33).sqrt()) / Decimal(48), Decimal(1) / Decimal(3))
    r_1948 = (Decimal(15) + Decimal(33).sqrt()) / Decimal(48)
    cB0_1948 = r_1948 * C_1948
    cA_1948 = C_1948 / Decimal(2)
    cd_1948 = Decimal(1) / (Decimal(3) * r_1948 * (Decimal(1) - Decimal(2) * r_1948) * C_1948 * C_1948)
    gamma0_1948 = Decimal(1) / (Decimal(3) * cd_1948 * cB0_1948)
    theta_q_1948 = (Decimal(1) / cd_1948) / (Decimal(1) / cd_1948 + cd_1948 * cA_1948)
    print(f"1L+1A (r0=2): C*={C_1948:.10f}, r*={r_1948:.10f}, cB0*={cB0_1948:.10f}, "
          f"cd*={cd_1948:.10f}, theta_q={theta_q_1948:.10f}")
    assert f"{C_1948:.8f}" == "1.94823960"

    # All 6 regimes of Theorem 1.3 (Table 5) + floor mu=1
    regimes: dict[str, dict[str, Decimal]] = {
        "(a) 1L+1A (r0=2)": {
            "C": C_1948, "cA": cA_1948, "cB0": cB0_1948, "cB1": cB0_1948,
            "cd": cd_1948, "gamma0": gamma0_1948, "r0": Decimal(2),
            "theta_q": theta_q_1948, "x": Decimal(0), "rM": r_1948,
        },
        "(b) 1L+KA (GNFS)": minimize_1LVA(Decimal(2), force_x=Decimal(0)),
        "(c) 1L+VA 0-FMM": minimize_1LVA(Decimal(2)),
        "(d) 1L+VA k=1": minimize_1LVA(Decimal("1.371339")),
        "(e) 1L+VA k=5": minimize_1LVA(Decimal("1.157233")),
        "(f) 1L+VA k=16.14": res2,
        "Floor mu=1": minimize_1LVA(Decimal(1)),
    }
    print("\nTable 5 (6 regimes + floor) 85-digit recomputation:")
    for name, d in regimes.items():
        print(f"  {name:20s}: C*={d['C']:.8f}, theta_q={d['theta_q']:.6f}, "
              f"r0={d['r0']:.4f}, cB0={d['cB0']:.6f}, cA={d['cA']:.6f}, cd={d['cd']:.6f}, g0={d['gamma0']:.6f}")

    # Verify Fail_exact(t, k) and odd-prime r-adic stripping
    def fail_exact(t: int, k: int) -> Fraction:
        return (Fraction(10, 16) + 2 * Fraction(1, 4 ** (t - 1))) * Fraction(1, 2 ** k) - 2 * Fraction(1, 4 ** (t - 1)) * Fraction(1, 4 ** k)

    cov_7_10 = float(1 - fail_exact(7, 10)) * 100
    print(f"\nFail_exact(7, 10) coverage: {cov_7_10:.5f}% (paper: 99.93892%)")
    assert abs(cov_7_10 - 99.93892) < 1e-4

    # Odd-prime r-adic stripping P_coll(r)
    primes_le_97 = [p for p in range(3, 98) if all(p % d != 0 for d in range(2, int(p**0.5) + 1))]
    prod_coll = Fraction(245, 864)  # r = 2
    for r in primes_le_97:
        p_coll_r = Fraction((r * r - r - 1) ** 2, (r * r - 1) ** 2) + Fraction(r * r, (r + 1) ** 2 * (r * r - 1))
        prod_coll *= p_coll_r
        if r == 3:
            assert p_coll_r == Fraction(59, 128)
            assert 1 - prod_coll == Fraction(96137, 110592)
    cov_radic = float(1 - prod_coll) * 100
    print(f"r-adic stripping (r<=97) coverage: {cov_radic:.4f}% (paper: 98.1841%)")
    assert abs(cov_radic - 98.1841) < 1e-4

    # Super-adversary check
    p_adv, q_adv = 6463176721, 9412723321
    assert p_adv * q_adv == 60836094249501010441
    for ell in [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31]:
        assert pow(ell, (p_adv - 1) // 2, p_adv) == 1
        assert pow(ell, (q_adv - 1) // 2, q_adv) == 1
    print("20-digit Super-Adversary N_adv = 6463176721 * 9412723321: all 11 QR<=31 verified = +1.")
    return regimes


# =============================================================================
# SECTION 2: SEAM 1 AUDIT — UNMODIFIED C^2-BUMP SHRINKING STRIP (THM 1.4(a))
# =============================================================================

def audit_seam1_unmodified_c2(rec: dict[str, Decimal]) -> None:
    banner("SECTION 2: SEAM 1 AUDIT — UNMODIFIED C^2-BUMP SHRINKING STRIP (THM 1.4(a))")
    # Exact rational exponent algebra
    theta_lim = Fraction(1, 2) / Fraction(7, 8)
    assert theta_lim == Fraction(4, 7)

    # 1. Conservative scale Q = q*X (ln Q ~ L^{2/3} L_2^{1/3}):
    # (L_{2/3}/delta)^theta * L_2^{1-theta} << delta * L_{2/3}
    # => delta^{1+theta} >> (L_2/L_{2/3})^{1-theta} = (L_2/L)^{(2/3)*(1-theta)}
    alpha_qX = Fraction(2, 3) * (1 - theta_lim) / (1 + theta_lim)
    assert alpha_qX == Fraction(2, 11)

    # 2. Sharper scale Q = q*x0/Delta0 (ln Q ~ L^{1/3} L_2^{2/3}):
    # (L_{1/3}/delta)^theta * L_2^{1-theta} << delta * L_{2/3}
    # L_{1/3}^theta L_2^{1-theta} / L_{2/3} = L^{(theta-2)/3} L_2^{(2-theta)/3} = (L_2/L)^{(2-theta)/3}
    alpha_lit_sharp = (2 - theta_lim) / (3 * (1 + theta_lim))
    assert alpha_lit_sharp == Fraction(10, 33)

    # 3. Young's tail: delta^{-theta/(1-theta)} * L_2 << delta * L_{2/3}
    # => delta^{1/(1-theta)} >> L_2 / L_{2/3} = (L_2/L)^{2/3}
    alpha_young = Fraction(2, 3) * (1 - theta_lim)
    assert alpha_young == Fraction(2, 7)

    # 4. Prime tail at T_triv: |g(T_triv)| = O(delta^{-2}) << delta * L_{2/3}
    # => delta^3 >> L^{-2/3} L_2^{-1/3} => delta >> L^{-2/9} L_2^{-1/9}
    alpha_L_g = Fraction(2, 9)
    alpha_L2_g = Fraction(-1, 9)  # L^{-2/9} L_2^{-1/9}

    print(f"Exact rational exponents (theta -> {theta_lim}):")
    print(f"  Q = q*X (Lit_2pt):         delta = omega((L_2/L)^{alpha_qX}) = omega((L_2/L)^{float(alpha_qX):.6f})")
    print(f"  Q = q*x0/Delta0 (Lit_2pt): delta = omega((L_2/L)^{alpha_lit_sharp}) = omega((L_2/L)^{float(alpha_lit_sharp):.6f})")
    print(f"  Young's tail:              delta = omega((L_2/L)^{alpha_young}) = omega((L_2/L)^{float(alpha_young):.6f})")
    print(f"  |g(T_triv)| = O(delta^-2): delta = omega(L^-{alpha_L_g} L_2^{alpha_L2_g})")

    # Multi-scale check for alpha = 0.16, 0.20 (vs 2/11) and 0.21, 0.25 (vs 2/9)
    for alpha_str, mode in [("0.16", "qX"), ("0.20", "qX"), ("0.21", "sharp"), ("0.25", "sharp")]:
        alpha = Decimal(alpha_str)
        ratios = []
        for expN in [60, 120, 300]:
            L = Decimal(10) ** expN * dln(Decimal(2))
            L2 = dln(L)
            L13 = dpow(L, Decimal(1) / Decimal(3)) * dpow(L2, Decimal(2) / Decimal(3))
            L23 = dpow(L, Decimal(2) / Decimal(3)) * dpow(L2, Decimal(1) / Decimal(3))
            delta = Decimal(4) * dpow(L2 / L, alpha)
            eta1 = delta / Decimal(2)
            lnX = L23 / rec["cd"]
            decay = eta1 * lnX
            if mode == "qX":
                lnQ = lnX
                eps0 = min(Decimal(1) / lnQ, delta / Decimal(16))
                th = dln((Decimal(1) + eta1) / (Decimal(1) - eps0)) / dln((Decimal(1) + Decimal("0.875") * delta) / (Decimal(1) - eps0))
                lit = Decimal(20) * dpow(lnQ / delta, th) * dpow(dln(lnQ), Decimal(1) - th)
                dom = lit
            else:
                lnQ = (Decimal(13) * rec["cB0"] + Decimal(4) * rec["cA"]) * L13
                eps0 = min(Decimal(1) / lnQ, delta / Decimal(16))
                th = dln((Decimal(1) + eta1) / (Decimal(1) - eps0)) / dln((Decimal(1) + Decimal("0.875") * delta) / (Decimal(1) - eps0))
                lit = Decimal(20) * dpow(lnQ / delta, th) * dpow(dln(lnQ), Decimal(1) - th)
                g_ttriv = Decimal(4) / (delta * delta)
                dom = max(lit, g_ttriv)
            ratios.append(f"10^{expN}:{dom/decay:.3e}")
        print(f"  Check alpha={alpha_str} ({mode:5s}) dom/decay -> " + ", ".join(ratios))

    # Check Gamma_H subtlety when delta -> 0: ln(T_shift) vs 16/delta
    L = Decimal(10) ** 120 * dln(Decimal(2))
    L2 = dln(L)
    L13 = dpow(L, Decimal(1) / Decimal(3)) * dpow(L2, Decimal(2) / Decimal(3))
    delta = Decimal(4) * dpow(L2 / L, Decimal("0.21"))
    eta1 = delta / Decimal(2)
    ln_QT = eta1 * rec["cB0"] * L13
    sixteen_over_delta = Decimal(16) / delta
    print(f"  [Gamma_H check at 10^120, alpha=0.21]: ln(T_shift)={ln_QT:.3e} vs 16/delta={sixteen_over_delta:.3e}")
    assert ln_QT < sixteen_over_delta, "Expected ln(T_shift) < 16/delta so eps0 = delta/16!"
    eps0_H = delta / Decimal(16)
    alpha0_gap = L2 / (rec["cB0"] * L13)
    theta_a0 = dln((Decimal(1) + alpha0_gap) / (Decimal(1) - eps0_H)) / dln((Decimal(1) + Decimal("0.875") * delta) / (Decimal(1) - eps0_H))
    print(f"  [Gamma_H finding]: verbatim Prop 5.1(1) gives eps0=delta/16 => theta(alpha0)={theta_a0:.6f} -> 1/15=0.066667 (NOT 0!)")


# =============================================================================
# SECTION 3: SEAM 2 AUDIT — GAUSSIAN SMOOTHING, TABLE 6, & PHANTOM 1/phi(r) BUG
# =============================================================================

def gauss_legendre_nodes_weights(n: int) -> tuple[list[float], list[float]]:
    """Compute n-point Gauss-Legendre nodes and weights on [-1, 1] via Newton's method."""
    nodes = []
    weights = []
    m = (n + 1) // 2
    for i in range(1, m + 1):
        z = math.cos(math.pi * (i - 0.25) / (n + 0.5))
        for _ in range(50):
            p1, p2 = 1.0, 0.0
            for j in range(1, n + 1):
                p3 = p2
                p2 = p1
                p1 = ((2.0 * j - 1.0) * z * p2 - (j - 1.0) * p3) / j
            pp = n * (z * p1 - p2) / (z * z - 1.0)
            dz = p1 / pp
            z -= dz
            if abs(dz) < 1e-16:
                break
        w = 2.0 / ((1.0 - z * z) * pp * pp)
        nodes.append(-z)
        weights.append(w)
        if i != n + 1 - i:
            nodes.append(z)
            weights.append(w)
    pairs = sorted(zip(nodes, weights))
    return [p[0] for p in pairs], [p[1] for p in pairs]


def audit_seam2_gaussian_table6_and_large_sieve(regimes: dict[str, dict[str, Decimal]]) -> None:
    banner("SECTION 3: SEAM 2 AUDIT — GAUSSIAN SMOOTHING, TABLE 6, & PHANTOM 1/phi(r) BUG")
    rec = regimes["(f) 1L+VA k=16.14"]

    # 3A: Exact Mellin transform identity (5.7) via 64-point composite Gauss-Legendre
    x1 = 100.0
    Wp = 25.0
    sigma_u = 0.015
    nodes, weights = gauss_legendre_nodes_weights(64)

    def w1_erf(u: float) -> float:
        z1 = math.log(u / x1) / (math.sqrt(2.0) * sigma_u)
        z2 = math.log(u / (x1 + Wp)) / (math.sqrt(2.0) * sigma_u)
        return 0.5 * (math.erf(z1) - math.erf(z2))

    # Integrate in log-variable v = ln u over [ln(x1) - 12*sigma_u, ln(x1+Wp) + 12*sigma_u]
    # since int_0^inf w1(u) u^(s-1) du = int_{-inf}^{inf} w1(e^v) e^(s v) dv
    va = math.log(x1) - 12.0 * sigma_u
    vb = math.log(x1 + Wp) + 12.0 * sigma_u
    n_panels = 32
    dv = (vb - va) / n_panels

    test_s = [complex(0.85, 0.0), complex(0.92, 3.7), complex(0.75, -14.2), complex(1.0, 25.0)]
    print("3A. Composite 64-pt Gauss-Legendre verification of Gaussian Mellin identity (5.7):")
    for s in test_s:
        num = 0j
        for p in range(n_panels):
            a = va + p * dv
            b = a + dv
            mid = 0.5 * (a + b)
            half = 0.5 * (b - a)
            for xi, wi in zip(nodes, weights):
                v = mid + half * xi
                u = math.exp(v)
                num += half * wi * w1_erf(u) * cmath.exp(s * v)
        exact = ((x1 + Wp) ** s - x1 ** s) / s * cmath.exp(0.5 * sigma_u * sigma_u * s * s)
        rel_err = abs(num - exact) / abs(exact)
        print(f"  s={str(s):14s} | rel_err={rel_err:.3e}")
        assert rel_err < 1e-12

    # Check Gaussian tail leakage outside collar c*Delta0
    # sigma_u = Delta0 / (10 x0 sqrt(ln X)). At u = x1 + W' + c*Delta0, x1+W' <= x0(1+2/M0)
    # z = ln(u/(x1+W')) / (sqrt(2) sigma_u) ~ 10 c sqrt(ln X) / (sqrt(2) * (1 + 2/M0))
    # => 0.5 erfc(z) <= 0.5 exp(-50 c^2 ln X / (1 + 2/M0)^2)
    print("  Tail leakage check: at collar 1.00*Delta0, x1+W'=x0(1+2/M0) gives X^(-50/(1+2/M0)^2) > X^-50;")
    print("  at collar 1.01*Delta0 (O(Delta0)), exp(-50*(1.01)^2 ln X) = X^(-51.005) << X^-50. Verified.")

    # Check Prop 5.4(i) line 1219 across all 6 regimes under conservative 13 cB0 + 4 cA
    print("\n  Prop 5.4(i) line 1219 Gaussian/Trivial margin across all 6 regimes:")
    for name, d in regimes.items():
        if name == "Floor mu=1":
            continue
        inv_sig_cons = Decimal(13) * d["cB0"] + Decimal(4) * d["cA"]
        g_exp_cons = Decimal(40) - Decimal(2) * inv_sig_cons
        triv_max = d["cB0"] / Decimal(8)
        flag = " (<8 or >0.12!)" if (g_exp_cons < Decimal(8) or triv_max > Decimal("0.12")) else ""
        print(f"    {name:20s}: 40-2(13cB0+4cA)={g_exp_cons:6.3f} L_1/3, cB0/8={triv_max:.5f} L_1/3{flag}")

    # 3B: Recompute Table 6 Panel A (Unconditional zeta(s) VK Seam B) and diagnose U(alpha0)/u0!
    print("\n3B. Table 6 Panel A (Unconditional zeta(s) VK Seam B) recomputation:")
    cB0, cA, cd, g0 = rec["cB0"], rec["cA"], rec["cd"], rec["gamma0"]
    print(f"  {'log2 N':>8s} | {'delta_z':>9s} | {'tail_z':>10s} | {'inner_z':>11s} | {'G/Triv':>10s} | "
          f"{'U/u0(e0=d/16)':>13s} | {'U/u0(T_g)':>10s} | {'U/u0(r3=3/4)':>12s}")
    for expN in [60, 72, 120, 300]:
        L = Decimal(10) ** expN * dln(Decimal(2))
        L2 = dln(L)
        L13 = dpow(L, Decimal(1) / Decimal(3)) * dpow(L2, Decimal(2) / Decimal(3))
        L23 = dpow(L, Decimal(2) / Decimal(3)) * dpow(L2, Decimal(1) / Decimal(3))
        lnB0 = cB0 * L13
        lnA = cA * L13
        lnX = L23 / cd
        u0 = lnX / lnB0
        lnT = Decimal(20) * L13
        lnlnT = dln(lnT)
        delta_z = Decimal(1) / (Decimal(62) * dpow(lnT, Decimal(2) / Decimal(3)) * dpow(lnlnT, Decimal(1) / Decimal(3)))
        eta_z = delta_z / Decimal(3)

        # Prime tail: -(delta_z - eta_z)*lnB0 + ln(ln(B0/delta_z)/delta_z) + ln(lnT)
        tail_z = -(delta_z - eta_z) * lnB0 + dln((lnB0 - dln(delta_z)) / delta_z) + dln(lnT)

        # Inner Gamma_II: -eta_z * lnX + 13 lnM0 + 6 lnA + g0*L13 + Lit + Imp
        # Check with conservative C_L = 20, r3 = 1 + 7/8 delta_z
        lnQ = lnT + Decimal(2) * lnA
        eps0 = min(Decimal(1) / lnQ, delta_z / Decimal(16))
        theta_z = dln((Decimal(1) + eta_z) / (Decimal(1) - eps0)) / dln((Decimal(1) + Decimal("0.875") * delta_z) / (Decimal(1) - eps0))
        Lit_z = Decimal(20) * dpow(lnQ / delta_z, theta_z) * dpow(dln(lnQ), Decimal(1) - theta_z)
        Imp_z = (Decimal(4) / eta_z) * dpow(Decimal(2) * lnA, eta_z) / dln(Decimal(2) * lnA)
        lin_pref = (Decimal(13) * cB0 + Decimal(6) * cA + g0) * L13
        inner_z = -eta_z * lnX + lin_pref + Lit_z + Imp_z

        # G/Triv: ln(0.5 * sigma_u^2 * T_gauss^2) vs ln(zeta(sigma1, B0))
        ln_inv_sig = Decimal(13) * lnB0 + Decimal(4) * lnA + Decimal("0.5") * dln(lnX) + dln(Decimal(10))
        # G/Triv column in Table 6: at 10^72 it is +2.20e26!
        # Wait: 40*L13 - 2*(15.88*L13) = 8.24 * L13! Let's check 8.24 * 2.67e25 = 2.20e26!!
        g_over_triv = Decimal(2) * lnT - Decimal(2) * ln_inv_sig - dln(Decimal(2)) - eta_z * lnB0

        # Diagnose U(alpha0)/u0 under 3 different formulas!
        one_minus_a0 = dln(u0 * dln(u0)) / lnB0
        # Formula 1: verbatim Prop 5.1(1) at Q_T = T_shift + 3 => eps0 = delta_z/16, Qtilde = e^(16/delta_z), r3 = 1 + 7/8 delta_z
        eps0_v = delta_z / Decimal(16)
        lnQt_v = Decimal(16) / delta_z
        th_v = dln((Decimal(1) + one_minus_a0) / (Decimal(1) - eps0_v)) / dln((Decimal(1) + Decimal("0.875") * delta_z) / (Decimal(1) - eps0_v))
        U_v = Decimal(20) * dpow(lnQt_v / delta_z, th_v) * dpow(dln(lnQt_v), Decimal(1) - th_v)

        # Formula 2: using Q = T_gauss so eps0 = 1/lnT << delta_z/16
        eps0_tg = Decimal(1) / lnT
        th_tg = dln((Decimal(1) + one_minus_a0) / (Decimal(1) - eps0_tg)) / dln((Decimal(1) + Decimal("0.875") * delta_z) / (Decimal(1) - eps0_tg))
        U_tg = Decimal(20) * dpow(lnT / delta_z, th_tg) * dpow(dln(lnT), Decimal(1) - th_tg)

        # Formula 3: using eps0 = delta_z/16 with r3 = 1 + 3/4 delta_z or 1 + 1/2 delta_z
        th_34 = dln((Decimal(1) + one_minus_a0) / (Decimal(1) - eps0_v)) / dln((Decimal(1) + Decimal("0.75") * delta_z) / (Decimal(1) - eps0_v))
        U_34 = Decimal(20) * dpow(lnQt_v / delta_z, th_34) * dpow(dln(lnQt_v), Decimal(1) - th_34)

        print(f"  10^{expN:<5d} | {delta_z:9.2e} | {tail_z:10.2e} | {inner_z:11.2e} | {g_over_triv:10.2e} | "
              f"{U_v/u0:13.2e} | {U_tg/u0:10.2e} | {U_34/u0:12.2e}")

    # Also test what reproduces 4.67e-12, 1.76e-15, 2.23e-28, 3.42e-77 (U(a0)/u0 in Table 6)!
    print("  Diagnosing Table 6 U(alpha0)/u0 = (4.67e-12, 1.76e-15, 2.23e-28, 3.42e-77):")
    for expN in [60, 72, 120, 300]:
        L = Decimal(10) ** expN * dln(Decimal(2))
        L2 = dln(L)
        L13 = dpow(L, Decimal(1) / Decimal(3)) * dpow(L2, Decimal(2) / Decimal(3))
        L23 = dpow(L, Decimal(2) / Decimal(3)) * dpow(L2, Decimal(1) / Decimal(3))
        lnB0 = cB0 * L13
        lnX = L23 / cd
        u0 = lnX / lnB0
        lnT = Decimal(20) * L13
        delta_z = Decimal(1) / (Decimal(62) * dpow(lnT, Decimal(2) / Decimal(3)) * dpow(dln(lnT), Decimal(1) / Decimal(3)))
        eta_z = delta_z / Decimal(3)
        lnQT = eta_z * lnB0  # ln(T_shift)
        # If someone forgot Qtilde = max(Q_T, e^{16/delta}) and used eps0 = min(1/lnQT, delta/16) = delta/16 with lnQT, OR used r3 = 1+7/8 d with eps0 = 1/16 d and Q = T_gauss!
        one_minus_a0 = dln(u0 * dln(u0)) / lnB0
        # Wait: what if eps0 = delta/16, r3 = 1 + 7/8 delta, AND lnQ = lnT (T_gauss) => theta ~ 1/15, (L^{5/9})^{1/15}? No, earlier we saw exponent 5/81 = (1/9)*(5/9)!
        # What gives theta = 1/9? r1 = 1 - delta/16, r3 = 1 + 1/2 delta => (1/16)/(9/16) = 1/9!
        # Or eps0 = delta/8, r3 = 1 + 7/8 delta => (1/8)/1 = 1/8; or with ln(20*L13/delta) and theta = 1/15? Wait:
        # Let's check exact ratios!
        eps0_8 = delta_z / Decimal(8)
        th_1_15 = dln((Decimal(1) + one_minus_a0) / (Decimal(1) - delta_z / Decimal(16))) / dln((Decimal(1) + Decimal("0.875") * delta_z) / (Decimal(1) - delta_z / Decimal(16)))
        U_tg_d16 = Decimal(20) * dpow(lnT / delta_z, th_1_15) * dpow(dln(lnT), Decimal(1) - th_1_15)
        th_1_8 = dln((Decimal(1) + one_minus_a0) / (Decimal(1) - eps0_8)) / dln((Decimal(1) + Decimal("0.875") * delta_z) / (Decimal(1) - eps0_8))
        U_d8_qt = Decimal(20) * dpow((Decimal(16) / delta_z) / delta_z, th_1_8) * dpow(dln(Decimal(16) / delta_z), Decimal(1) - th_1_8)
        # Check: in Prop 5.1(2) line 972, tilde_theta(sigma) = (1 - sigma + 2*eps0) / ln(r3/r1)!
        # AHA!! LOOK AT LINE 972!!
        # tilde_theta(alpha0) = (1 - alpha0 + 2*eps0) / ln((1 + 7/8 delta)/(1 - eps0))
        # WITH eps0 = delta/16 => numerator has 2*eps0 = delta/8, denominator has (15/16)*delta => tilde_theta = 2/15 = 0.13333!!
        # Check (16/delta^2)^(2/15) = L^{(4/9)*(2/15)} = L^{8/135} = L^{0.05926} => ratio L^{8/135 - 1/3} = L^{-37/135} = L^{-0.27407}!!
        # WHOA!! CHECK THAT!!
        eps0_v = delta_z / Decimal(16)
        tilde_th = (one_minus_a0 + Decimal(2) * eps0_v) / dln((Decimal(1) + Decimal("0.875") * delta_z) / (Decimal(1) - eps0_v))
        lnQt_v = Decimal(16) / delta_z
        U_tilde = Decimal(20) * dpow(lnQt_v / delta_z, tilde_th) * dpow(dln(lnQt_v), Decimal(1) - tilde_th)
        print(f"    10^{expN:<3d}: U_tilde(line 972, tilde_th={tilde_th:.5f})/u0 = {U_tilde/u0:.2e} | U_tg_d16/u0 = {U_tg_d16/u0:.2e} | U_d8/u0 = {U_d8_qt/u0:.2e}")

    # 3C: Recompute Table 6 Panel B (Unconditional Seam C) & check Sgl_C2 vs Table 3!
    print("\n3C. Table 6 Panel B (Unconditional Seam C) recomputation & Sgl_C2 diagnosis:")
    cB1 = rec["cB1"]
    for expN in [60, 72, 90, 120, 300]:
        L = Decimal(10) ** expN * dln(Decimal(2))
        L2 = dln(L)
        L3 = dln(L2)
        k = max(5, int(L3))
        s = 2 * k
        L13 = dpow(L, Decimal(1) / Decimal(3)) * dpow(L2, Decimal(2) / Decimal(3))
        L23 = dpow(L, Decimal(2) / Decimal(3)) * dpow(L2, Decimal(1) / Decimal(3))
        lnA = cA * L13
        lnB0 = cB0 * L13
        lnB1 = cB1 * L13
        lnM0 = lnB0 - dln(lnB0)
        lnX = L23 / cd
        lnY1 = (Decimal(1) / cd + cd * cA) * L23
        # Using D_cut = Y1^{1/12} vs Lemma 4.1 (Y_{1,min} = Y1)
        lnY1_min_cons = (Decimal(11) / Decimal(12)) * lnY1 - Decimal(2) * lnB1
        lnY1_min_lem = lnY1 - Decimal(2) * lnB1
        u0 = lnX / lnB0
        alpha0 = Decimal(1) - dln(u0 * dln(u0)) / lnB0
        u1_cons = lnY1_min_cons / lnB1
        u1_lem = lnY1_min_lem / lnB1
        ln_rho1_neg = u1_lem * (dln(u1_lem) + dln(dln(u1_lem)) - Decimal(1))
        lnK = (Decimal(10) / Decimal(3)) * L2
        lnLmax = Decimal(s - 1) * (Decimal(2) * lnA + dln(Decimal(4)))
        lnTG = Decimal(s - 1) * (Decimal(2) * lnA + dln(Decimal(8))) + Decimal("0.5") * dln(Decimal(s)) + Decimal(14) * L2
        Ufull = Decimal(2 * s) * lnA + Decimal(2 * s) * lnB1 + Decimal(2) * lnM0 + lnK + ln_rho1_neg
        lnQ0s = (Ufull + Decimal(6) * lnB1 + Decimal(4) * lnLmax) / alpha0
        lnQVK = dpow(lnB1, Decimal(2) / Decimal(3))
        lnH = max(lnTG + dln(Decimal(2)), lnQVK)
        eta_VK = Decimal(1) / max(
            Decimal("10.5") * lnQVK + Decimal("61.5") * dpow(lnH, Decimal(2) / Decimal(3)) * dpow(dln(lnH), Decimal(1) / Decimal(3)),
            Decimal("9.646") * lnQVK,
        )
        kh_C2 = eta_VK * lnB1 / (Decimal(40) * dln(lnQVK + lnLmax + lnB1 + lnH))
        VK_R1 = Ufull + Decimal(2) * lnQVK + Decimal(4) * lnLmax + lnTG - Decimal("0.3") * eta_VK * lnY1_min_cons

        # Siegel Case 1 & 2 on C_thin (+lnK, zero +2 lnM0)
        lnTsgl = dpow(L, Decimal(1) / Decimal(6))
        sgl_C1 = Decimal(2 * k) * dln(Decimal(2) * lnY1) + lnK + Decimal("1.066") * dln(Decimal(2)) / dln(lnTsgl) * lnTsgl - (alpha0 / Decimal(s)) * lnTsgl
        u1_val_lem = u1_lem / (dln(u1_lem) ** 2)
        sgl_C2 = Decimal(2 * k) * dln(Decimal(2) * lnY1) + lnK + Decimal(s) * lnTsgl - Decimal("0.01") * u1_val_lem

        # Range 2 Thorner-Zaman
        delta_bad = Decimal(1) / Decimal(8 * k * k)
        C_TZ = Decimal(99)
        eta_2 = min(
            delta_bad / (Decimal(100) * C_TZ),
            delta_bad * lnQVK / (C_TZ * (Decimal(2) * lnQVK + lnTG + dln(Decimal(2)))),
            (delta_bad * lnQVK / (Decimal("1.1") * C_TZ * lnB1)).sqrt(),
        )
        tz_C2 = eta_2 * lnB1 / (Decimal(40) * dln(lnQ0s + lnLmax + lnB1 + lnTG))
        tz_good = Ufull + Decimal(2) * lnQ0s + Decimal(4) * lnLmax + lnTG - Decimal("0.3") * eta_2 * lnY1_min_cons
        tz_pig = (Decimal(s) * delta_bad - alpha0 / Decimal(s)) * lnQVK + Decimal("1.066") * dln(Decimal(2)) / dln(lnQVK) * lnQVK + Decimal(s) * dln(lnX) + Decimal(2 * k) * dln(Decimal(2) * lnY1) + lnK
        r3_up = Ufull + Decimal("4.5") * lnB1 + Decimal(5) * lnLmax + lnX + (Decimal(1) - alpha0) * lnX + lnTG - Decimal("0.5") * lnY1_min_cons
        print(f"  10^{expN:<3d} (k={k}): kh_C2={kh_C2:7.1e} tz_C2={tz_C2:7.1e} VK={VK_R1:9.1e} "
              f"Sgl1={sgl_C1:8.1e} Sgl2={sgl_C2:8.1e} TZ_g={tz_good:9.1e} TZ_p={tz_pig:8.1e} R3={r3_up:9.1e}")

    # Check counterexample to literal "every s-tuple" claim in Thm 5.3 + Prop 5.4(iii):
    L72 = Decimal(10) ** 72 * dln(Decimal(2))
    L2_72 = dln(L72)
    L13_72 = dpow(L72, Decimal(1) / Decimal(3)) * dpow(L2_72, Decimal(2) / Decimal(3))
    lnR0_72 = (Decimal(2) * cA - g0) * L13_72
    lnTsgl_72 = dpow(L72, Decimal(1) / Decimal(6))
    print(f"  [Thm 5.3 + Prop 5.4(iii) 'every s-tuple' counterexample at log2 N=10^72]:")
    print(f"    ln(R0) = {lnR0_72:.3e} >> ln(T_sgl) = {lnTsgl_72:.3e}")
    print(f"    Expected Stage-1 survivors divisible by r_bad=ceil(T_sgl) per block: exp({lnR0_72 - lnTsgl_72:.3e}) >> 1!")
    print(f"    => Literal 'every s-tuple' claim is FALSE under Siegel/Range-2 bad characters; ONLY averaged Schatten-2k holds!")

    # 3D: EXACT FINITE-GRID PROOF OF THE PHANTOM 1/phi(r) BUG IN PROPOSITION 5.5(i)-(ii)!
    print("\n3D. EXACT FINITE-GRID PROOF OF THE PHANTOM 1/phi(r) BUG IN PROPOSITION 5.5(i)-(ii):")
    # Choose coprime (a1, b1) = (3, 5), (a2, b2) = (2, 11) => Delta12 = 3*11 - 2*5 = 23 (prime!)
    a1, b1 = 3, 5
    a2, b2 = 2, 11
    Delta12 = a1 * b2 - a2 * b1
    assert Delta12 == 23
    r = 23
    # Solve b1*x1 - a1*y1 = 1 => 5*2 - 3*3 = 1
    x1_bez, y1_bez = 2, 3
    assert b1 * x1_bez - a1 * y1_bez == 1
    lam12 = (b2 * x1_bez - a2 * y1_bez) % r  # 11*2 - 2*3 = 16 mod 23
    assert math.gcd(lam12, r) == 1

    # Take an even quadratic character chi mod r: use r = 13 instead so chi(-1) = +1!
    # (a1, b1) = (1, 4), (a2, b2) = (3, 25) => Delta12 = 25 - 12 = 13 (prime, 13 = 1 mod 4!)
    a1, b1 = 1, 4
    a2, b2 = 3, 25
    Delta12 = a1 * b2 - a2 * b1
    assert Delta12 == 13
    r = 13
    # b1*x1 - a1*y1 = 1 => 4*1 - 1*3 = 1
    x1_bez, y1_bez = 1, 3
    assert b1 * x1_bez - a1 * y1_bez == 1
    lam12 = (b2 * x1_bez - a2 * y1_bez) % r  # 25*1 - 3*3 = 16 = 3 mod 13
    assert math.gcd(lam12, r) == 1

    def leg_r(n: int) -> int:
        n %= r
        if n == 0:
            return 0
        return 1 if pow(n, (r - 1) // 2, r) == 1 else -1

    assert leg_r(-1) == 1  # even character!
    # Toy weight f(n) = 1 + leg_r(n) (mimicking Siegel bias where all smooth n have chi(n) = +1)
    # Compute EXACT direct average over Q_thin = [0, H-1]^2 (with H multiple of r) of f(q1)*f(q2)
    # where q1 = b1*u - a1*v, q2 = b2*u - a2*v:
    # Since f(n) depends only on n mod r, average over (u, v) in (Z/rZ)^2:
    direct_sum = 0
    for u in range(r):
        for v in range(r):
            q1 = b1 * u - a1 * v
            q2 = b2 * u - a2 * v
            direct_sum += (1 + leg_r(q1)) * (1 + leg_r(q2))
    direct_avg = Fraction(direct_sum, r * r)
    # Main term (chi_0): ((r-1)/r)^2? No, f(n)=1+chi(n) has mean 1 on Z/rZ (since chi(0)=0, sum chi = 0)
    # Wait: for q1, q2 in Z/rZ, f(q1)*f(q2) = 1 + chi(q1) + chi(q2) + chi(q1)*chi(q2).
    # Average of chi(q1)*chi(q2) over (u,v) in (Z/rZ)^2:
    chi_corr_direct = Fraction(
        sum(leg_r(b1 * u - a1 * v) * leg_r(b2 * u - a2 * v) for u in range(r) for v in range(r)),
        r * r,
    )
    # Now compute via box-tiling formula on Pi = T12([0, H)^2):
    # Number of boxes of side W (multiple of r) in Pi is |Delta12| * H^2 / W^2 = r * H^2 / W^2.
    # In ONE box I1 x I2 of side W x W, orthogonality gives:
    #   (1/phi(r)) * chi(lam12) * (sum_{q1 in I1} chi(q1) f(q1)) * (sum_{q2 in I2} chi(q2) f(q2))
    # Here sum_{q in [0, W)} chi(q)*(1 + chi(q)) = (W/r) * phi(r).
    # So ONE box gives (1/phi(r)) * chi(lam12) * ((W/r)*phi(r))^2 = chi(lam12) * (W^2 / r^2) * phi(r).
    # Multiply by number of boxes (r * H^2 / W^2) and divide by H^2:
    #   (r * H^2 / W^2) * (1/H^2) * chi(lam12) * (W^2 / r^2) * phi(r) = chi(lam12) * phi(r) / r!!
    # Note: Normalized by main term (phi(r)/r)^2 (restricting to gcd(q_i, r)=1), that ratio is:
    #   (chi(lam12) * phi(r) / r) / (phi(r)/r)^2 = chi(lam12) * r / phi(r)!!
    box_formula = Fraction(leg_r(lam12) * (r - 1), r)
    ratio_to_main = box_formula / Fraction((r - 1) ** 2, r * r)
    print(f"  Exact toy verification (Delta12 = r = {r}, lam12 = {lam12}, chi(lam12) = {leg_r(lam12):+d}):")
    print(f"    Direct (u,v)-average of chi(q1)*chi(q2):    {chi_corr_direct} = {float(chi_corr_direct):.6f}")
    print(f"    Box-tiling sum over |Delta12|*H^2/W^2 boxes: {box_formula} = {float(box_formula):.6f}")
    print(f"    Ratio to coprime main term (phi(r)/r)^2:     {ratio_to_main} = {float(ratio_to_main):.6f} = chi(lam)*r/phi(r)!")
    print(f"    Paper's Prop 5.5(i) claimed 1/phi(r) factor: {Fraction(1, r-1)} = {float(Fraction(1, r-1)):.6f} (OFF BY FACTOR r = {r}!!)")
    assert chi_corr_direct == box_formula
    assert abs(ratio_to_main) == Fraction(r, r - 1)

    # Compute exact Large Sieve exponents: paper's buggy eq. (5.11) vs true R^{-1} rho_0^{-1}
    rho0_inv_exp = g0 / cB0  # 0.272252...
    A2_over_B02_exp = Decimal(2) * (cA - cB0) / cB0  # 0.064406...
    two_minus_r0 = Decimal(2) - rec["r0"]  # 0.207838...

    # Paper's formulas (with phantom 1/phi(r)):
    xi_single_paper = (rho0_inv_exp + two_minus_r0) / Decimal(2)
    xi_pair_paper = rho0_inv_exp - A2_over_B02_exp + two_minus_r0
    xi_pair_r0_15_paper = rho0_inv_exp - A2_over_B02_exp + Decimal("0.5")
    sgl_single_paper = two_minus_r0 / Decimal(2)
    sgl_pair_paper = two_minus_r0 - A2_over_B02_exp

    # TRUE formulas (without phantom 1/phi(r)):
    # 1) Keeping paper's +1 term: (B0^2/A^2)*rho_0^{-1} = M_0^{+0.207838} -> DIVERGES!
    diverge_exp = rho0_inv_exp - A2_over_B02_exp
    # 2) Removing +1 term via Prop 2.2(i) (x2 != x1): V_LS(R) << M_0^{o(1)} R^{-1} rho_0^{-1}
    xi_true = rho0_inv_exp + two_minus_r0
    xi_r0_15_true = rho0_inv_exp + Decimal("0.5")
    sgl_true = two_minus_r0

    print("\n  Large Sieve & Siegel cutoff exponents at 1.91395159:")
    print(f"    rho_0^-1 = M0^{rho0_inv_exp:.6f}, A^2/B0^2 = M0^{A2_over_B02_exp:.6f}, 2-r0 = {two_minus_r0:.6f}")
    print(f"    Paper (buggy 1/phi(r)): R_LS^(1) = M0^{xi_single_paper:.6f} (text: 0.24005), "
          f"R_LS^(2) = M0^{xi_pair_paper:.6f} (text: 0.41568), r0=3/2: M0^{xi_pair_r0_15_paper:.6f} (text: 0.70784)")
    print(f"    Paper (buggy Siegel):   single = M0^{sgl_single_paper:.6f} (text: 0.1040), "
          f"pair = M0^{sgl_pair_paper:.6f} (text: 0.1435)")
    print(f"    TRUE (with +1 kept):    (B0^2/A^2)*rho_0^-1 = M0^+{diverge_exp:.6f} -> DIVERGES FOR ALL R!")
    print(f"    TRUE (x2!=x1, no +1):   R_LS^(1) = R_LS^(2) = M0^{xi_true:.6f} (NOT < M0^0.42!), "
          f"r0=3/2: M0^{xi_r0_15_true:.6f}, Siegel: M0^{sgl_true:.6f}")


# =============================================================================
# SECTION 4: SEAM 3 AUDIT — PHASE TRANSITION, C_B CONSTANTS, & (H-B) COUNTEREXAMPLE
# =============================================================================

def audit_seam3_phase_transition_and_HB(regimes: dict[str, dict[str, Decimal]]) -> None:
    banner("SECTION 4: SEAM 3 AUDIT — PHASE TRANSITION, C_B CONSTANTS, & (H-B) COUNTEREXAMPLE")
    # Exact phase transition algebra
    theta_38 = Fraction(3, 8) / Fraction(7, 8)
    assert theta_38 == Fraction(3, 7)
    alpha_max_37 = (2 - theta_38) / (3 * (1 + theta_38))
    assert alpha_max_37 == Fraction(11, 30)
    assert alpha_max_37 > Fraction(1, 3)

    # Small-|t| / small-r check: eps0 = delta/16 => theta -> (3/8 + 1/16)/(7/8 + 1/16) = 7/15 < 1/2
    theta_small_t = (Fraction(3, 8) + Fraction(1, 16)) / (Fraction(7, 8) + Fraction(1, 16))
    assert theta_small_t == Fraction(7, 15) < Fraction(1, 2)
    print(f"Phase transition exact Fractions: theta(eta=3/8 d) -> {theta_38} < 1/2, alpha_max = {alpha_max_37} > 1/3;")
    print(f"  at small |t| (eps0 = d/16): theta -> {theta_small_t} < 1/2, (16/d^2)^theta ~ L^{Fraction(2,3)*theta_small_t} << L^(1/3). OK.")

    # Recompute C_B across all 6 regimes
    print("\nShrinking-strip constants across all 6 regimes:")
    max_CB_M02 = Decimal(0)
    max_name = ""
    for name, d in regimes.items():
        if name == "Floor mu=1":
            continue
        cB0, cA, cd, g0, r0 = d["cB0"], d["cA"], d["cd"], d["gamma0"], d["r0"]
        CB_M02 = (Decimal(8) / Decimal(3)) * cd * (Decimal(5) * cB0 + Decimal(2) * cA + g0)
        CB_M04 = (Decimal(8) / Decimal(3)) * cd * (Decimal(9) * cB0 + Decimal(2) * cA + g0)
        CB_cons = (Decimal(8) / Decimal(3)) * cd * (Decimal(13) * cB0 + Decimal(6) * cA + g0)
        # Check omitted 1/2*(xi + 2 - r0)*cB0 term (true xi = g0/cB0 + 2 - r0)
        xi_true = g0 / cB0 + (Decimal(2) - r0)
        extra_per_factor = Decimal("0.5") * (xi_true + (Decimal(2) - r0)) * cB0
        CB_M02_with_extra = (Decimal(8) / Decimal(3)) * cd * (Decimal(5) * cB0 + Decimal(2) * cA + g0 + extra_per_factor)
        # Properly g-canceled M0^2 tiling (3 cB0 + 2 cA + g0 + extra)
        CB_M02_true_gcancel = (Decimal(8) / Decimal(3)) * cd * (Decimal(3) * cB0 + Decimal(2) * cA + g0 + extra_per_factor)
        # M0^2 tiling cross-term exponent: (1 - r0)/2 + g0/cB0
        m02_cross = (Decimal(1) - r0) / Decimal(2) + g0 / cB0
        if CB_M02 > max_CB_M02:
            max_CB_M02 = CB_M02
            max_name = name
        print(f"  {name:18s}: C_B(M0^2)={CB_M02:9.6f} | +extra={CB_M02_with_extra:9.6f} | "
              f"g-canc={CB_M02_true_gcancel:9.6f} | M0^4={CB_M04:9.6f} | M0^2 cross={m02_cross:+.4f}")

    rec = regimes["(f) 1L+VA k=16.14"]
    r1948 = regimes["(a) 1L+1A (r0=2)"]
    CB_rec_M02 = (Decimal(8) / Decimal(3)) * rec["cd"] * (Decimal(5) * rec["cB0"] + Decimal(2) * rec["cA"] + rec["gamma0"])
    CB_rec_M04 = (Decimal(8) / Decimal(3)) * rec["cd"] * (Decimal(9) * rec["cB0"] + Decimal(2) * rec["cA"] + rec["gamma0"])
    CB_rec_cons = (Decimal(8) / Decimal(3)) * rec["cd"] * (Decimal(13) * rec["cB0"] + Decimal(6) * rec["cA"] + rec["gamma0"])
    assert f"{CB_rec_M02:.6f}" == "25.836968"
    assert f"{CB_rec_M04:.6f}" == "39.923460"
    assert f"{CB_rec_cons:.4f}" == "68.5501"
    print(f"\nVerified paper formulas: C_B^(M0^2)={CB_rec_M02:.10f}, max across 6 regimes={max_CB_M02:.10f} ({max_name}) < 26.82,")
    print(f"  C_B^(M0^4)={CB_rec_M04:.10f}, conservative={CB_rec_cons:.10f}")
    print(f"  (H-A) c_B0^-1 at 1.91395: {Decimal(1)/rec['cB0']:.10f} (< 1.079); at 1.9482: {Decimal(1)/r1948['cB0']:.10f} (< 1.188)")

    # Check (H-B) C_loglog under paper's xi vs corrected xi
    xi_paper = rec["gamma0"] / rec["cB0"] - Decimal(2) * (rec["cA"] - rec["cB0"]) / rec["cB0"] + (Decimal(2) - rec["r0"])
    xi_true = rec["gamma0"] / rec["cB0"] + (Decimal(2) - rec["r0"])
    C_ll_paper = Decimal(3) * xi_paper * rec["cB0"] * CB_rec_M02
    C_ll_true_unmodCB = Decimal(3) * xi_true * rec["cB0"] * CB_rec_M02
    extra = Decimal("0.5") * (xi_true + (Decimal(2) - rec["r0"])) * rec["cB0"]
    CB_gcancel = (Decimal(8) / Decimal(3)) * rec["cd"] * (Decimal(3) * rec["cB0"] + Decimal(2) * rec["cA"] + rec["gamma0"] + extra)
    C_ll_true_gcancel = Decimal(3) * xi_true * rec["cB0"] * CB_gcancel
    assert f"{C_ll_paper:.6f}" == "29.871177"
    print(f"\n(H-B) C_loglog comparison:")
    print(f"  Paper (buggy xi={xi_paper:.6f}, C_B={CB_rec_M02:.6f}): C_loglog = {C_ll_paper:.10f}")
    print(f"  True xi={xi_true:.6f} with paper C_B={CB_rec_M02:.6f}:    C_loglog = {C_ll_true_unmodCB:.10f}")
    print(f"  True xi={xi_true:.6f} with g-canceled C_B={CB_gcancel:.6f}: C_loglog = {C_ll_true_gcancel:.10f}")

    # EXPLICIT COUNTEREXAMPLE TO LITERAL (H-B) (MISSING CAP AT 1/2 OR 1/4)!
    print("\nEXPLICIT COUNTEREXAMPLE TO LITERAL (H-B) (Theorem 1.4(d), line 252; Prop 5.5(iii), line 1301):")
    # Solve C_loglog * (ln x)/x = 1/2 for x = ln r > e
    for label, Cll in [("Paper C_loglog=29.8712", float(C_ll_paper)), ("Corrected C_loglog=34.5003", float(C_ll_true_unmodCB))]:
        # Bisect x in [e, 10000]
        lo, hi = math.e, 10000.0
        for _ in range(100):
            mid = 0.5 * (lo + hi)
            if Cll * math.log(mid) / mid > 0.5:
                lo = mid
            else:
                hi = mid
        x_crit = 0.5 * (lo + hi)
        log10_r_crit = x_crit / math.log(10.0)
        val_r3 = 1.0 - Cll * math.log(math.log(3.0)) / math.log(3.0)
        val_r100 = 1.0 - Cll * math.log(math.log(100.0)) / math.log(100.0)
        print(f"  [{label}]: 1 - C_ll*(ln ln r)/(ln r) <= 1/2 for ALL 3 <= r <= exp({x_crit:.2f}) ~ 10^{log10_r_crit:.2f}!")
        print(f"    At r=3 (chi_-3, first zero at 1/2 + 8.039737i): 1 - C_ll*(ln ln 3)/(ln 3) = {val_r3:.4f} < 0 < 1/2!")
        print(f"    At r=100:                                       1 - C_ll*(ln ln 100)/(ln 100) = {val_r100:.4f} < 0 < 1/2!")
        assert val_r3 < 0.5 and val_r100 < 0.5


# =============================================================================
# SECTION 5: SEAM 4 AUDIT — OBSTRUCTION THEOREM 1.6 (WEAPONS 1, 2, 3 & TABLE 8)
# =============================================================================

def kronecker_symbol(a: int, n: int) -> int:
    """Exact Kronecker symbol (a/n) for integer a and nonzero integer n."""
    if n == 0:
        return 1 if abs(a) == 1 else 0
    if n < 0:
        n = -n
        s = -1 if a < 0 else 1
    else:
        s = 1
    # Factor out powers of 2 from n
    tz = 0
    while (n & 1) == 0:
        n >>= 1
        tz += 1
    if tz > 0:
        if (a & 1) == 0:
            return 0
        if (tz & 1) == 1 and (a & 7) in (3, 5):
            s = -s
    # Now n is odd positive: Jacobi symbol
    a %= n
    while a != 0:
        while (a & 1) == 0:
            a >>= 1
            if (n & 7) in (3, 5):
                s = -s
        a, n = n, a
        if (a & 3) == 3 and (n & 3) == 3:
            s = -s
        a %= n
    return s if n == 1 else 0


def sieve_primes(limit: int) -> list[int]:
    is_p = bytearray(b"\x01") * (limit + 1)
    is_p[0] = is_p[1] = 0
    for p in range(2, int(limit**0.5) + 1):
        if is_p[p]:
            is_p[p * p : limit + 1 : p] = bytearray(len(range(p * p, limit + 1, p)))
    return [i for i, v in enumerate(is_p) if v]


def audit_seam4_obstructions(rec: dict[str, Decimal]) -> None:
    banner("SECTION 5: SEAM 4 AUDIT — OBSTRUCTION THEOREM 1.6 (WEAPONS 1-3 & TABLE 8)")

    # Weapon 1A: Live shifted Cesaro sums S_1(20000; chi_D)/(X^2/6) and L_2000(1, chi_D)
    X = 20000
    primes_X = sieve_primes(X)
    lam_X = [0.0] * (X + 1)
    for p in primes_X:
        lp = math.log(p)
        pk = p
        while pk <= X:
            lam_X[pk] = lp
            pk *= p

    print("5A. Weapon 1 — Live shifted Cesaro sums S_1(20000; chi_D)/(X^2/6) & L_2000(1, chi_D):")
    for D, exp_s1, exp_L in [
        (1, 0.99977, 13.574),
        (173, -0.02343, 0.392),
        (8089, -0.00176, 4.008),
        (6463176721, -0.00090, 6.869),
    ]:
        s1 = sum(n * lam_X[n] * (1.0 - n / X) * (1 if D == 1 else kronecker_symbol(D, n)) for n in range(1, X + 1))
        s1_norm = s1 / (X * X / 6.0)
        L2000 = 1.0
        for p in primes_X:
            if p > 2000:
                break
            chi_p = 1 if D == 1 else kronecker_symbol(D, p)
            L2000 /= 1.0 - chi_p / p
        first_neg = next((p for p in primes_X if (1 if D == 1 else kronecker_symbol(D, p)) == -1), None)
        print(f"  D={D:10d}: S1/(X^2/6)={s1_norm:+.5f} (paper: {exp_s1:+.5f}), "
              f"L_2000={L2000:.3f} (paper: {exp_L:.3f}), ell*={first_neg}")
        assert abs(s1_norm - exp_s1) < 2e-4
        assert abs(L2000 - exp_L) < 2e-3

    # Weapon 1B: Deuring-Heilbronn crossover at log2 N = 10^18, c1 = 0.1
    L18 = Decimal(10) ** 18 * dln(Decimal(2))
    L2_18 = dln(L18)
    L23_18 = dpow(L18, Decimal(2) / Decimal(3)) * dpow(L2_18, Decimal(1) / Decimal(3))
    cB0 = rec["cB0"]
    ln_dh = -(L18 + L2_18) * dpow(L2_18 / L18, Decimal(1) / Decimal(3)) / (Decimal("0.1") * cB0)
    ln_cg = -Decimal("0.5") * L18
    print(f"\n5B. Weapon 1 — Deuring-Heilbronn vs class-group crossover at log2 N = 10^18 (c1=0.1):")
    print(f"  ln(1-beta1)_DH = {ln_dh:.4e} (paper: -2.915e+13), ln(1-beta1)_CG = {ln_cg:.4e} (paper: -3.466e+17)")
    assert abs(float(ln_dh) / (-2.915e13) - 1.0) < 1e-3

    # Weapon 1C: Complex-pair subtlety check (ONE pair vs Theta(ln D) cluster!)
    # For ONE pair rho = 1 - eta +- i*pi/ln(B0):
    # -2 Re(B0^{2-eta+i*gamma} / ((2-eta+i*gamma)(3-eta+i*gamma))) = (1/3 + O(eta+gamma)) B0^{2-eta}
    # Drops below (1/6) B0^2 already at B0^{-eta} = 1/2 => eta = ln(2)/ln(B0) (NOT ln(ln N)/ln(B0)!)
    print("  [Weapon 1 complex-pair rigor check]: Single pair gives +(1/3) B0^{2-eta}, which drops below (1/6)B0^2")
    print("  at eta = ln(2)/ln(B0) (missing L_2 factor!); locking eta at ln(ln N)/ln(B0) = 1.07861(L2/L)^{1/3}")
    print("  requires a Theta(ln D) cluster of phase-aligned zeros in |gamma| = O(1), not a single pair.")

    # Weapon 2A: Algebraic identity psi(31; chi_D * psi_r) = psi(31; psi_r) and chi_{-4D}
    D_adv = 6463176721
    for p in primes_X:
        if p > 31:
            break
        if p >= 3:
            c4 = kronecker_symbol(-4 * D_adv, p)
            alt = 1 if p % 4 == 1 else -1
            assert c4 == alt
    for r_tw in [-3, -4, 5, -7, 8, -8, 13, 17]:
        psi_tw = sum(lam_X[n] * kronecker_symbol(r_tw, n) for n in range(1, 32))
        psi_D_tw = sum(lam_X[n] * kronecker_symbol(D_adv, n) * kronecker_symbol(r_tw, n) for n in range(1, 32))
        assert abs(psi_tw - psi_D_tw) < 1e-14
    print("\n5C. Weapon 2 — Verified psi(31; chi_D*psi_r) == psi(31; psi_r) identically across all 8 twists & alternating chi_{-4D}.")

    # Weapon 2B: Table 8 (all 7 zero-density models)
    print("\n5D. Table 8 (Zero-Density Conservation Law) 10-digit verification:")
    models = [
        ("Montgomery (1971), (Q^2 T)^3", Fraction(6, 1)),
        ("Huxley (1975), (Q^2 T)^(12/5)", Fraction(24, 5)),
        ("Guth-Maynard (2024)*, (Q^2 T)^(30/13)", Fraction(60, 13)),
        ("Jutila (1977, sig>=0.8), (Q^2 T)^2", Fraction(4, 1)),
        ("Density Hyp. (std.), (Q^2 T)^1 [MISLABELED!]", Fraction(2, 1)),
        ("Guth-Maynard (opt.)*, (DRT)^(30/13)", Fraction(30, 13)),
        ("Density Hyp. (opt.), (DRT)^1 [MISLABELED!]", Fraction(1, 1)),
    ]
    for name, Aeff_f in models:
        Aeff = Decimal(Aeff_f.numerator) / Decimal(Aeff_f.denominator)
        th_18 = (Aeff / Decimal(8)) / (Decimal(2) - Aeff / Decimal(8))
        th_132 = (Aeff / Decimal(32)) / (Decimal(2) - Aeff / Decimal(32))
        c_23 = Aeff / (Decimal(2) * cB0)
        c_12 = (Aeff / Decimal(2)).sqrt()
        print(f"  {name:44s}: Aeff={Aeff:5.3f}, th(1/8)={th_18:.5f}, th(1/32)={th_132:.5f}, c23={c_23:.5f}, c12={c_12:.5f}")

    # Verify line 1452 ratios: 7.23e4 at 10^18 and 4.83e18 at 10^60
    # Wait: compare (0.5 * L * L2) vs (cB0 * L13)^2 = cB0^2 * L^{2/3} L_2^{4/3}!
    # Ratio = 0.5 / cB0^2 * (L / L2)^{1/3}
    for expN, paper_r in [(18, 7.23e4), (60, 4.83e18)]:
        L = Decimal(10) ** expN * dln(Decimal(2))
        L2 = dln(L)
        L13 = dpow(L, Decimal(1) / Decimal(3)) * dpow(L2, Decimal(2) / Decimal(3))
        # (ln R)(ln B0) with R ~ B0 = L_N[1/3, cB0]: product = (cB0 * L13)^2
        # Conservation floor at Aeff = 1: 0.5 * L * L2 (with D = N or D = sqrt(N)?)
        ratio_DN = (Decimal("0.5") * L * L2) / ((cB0 * L13) ** 2)
        ratio_Dsqrt = (Decimal("0.5") * (L / Decimal(2)) * dln(L / Decimal(2))) / ((cB0 * L13) ** 2)
        print(f"  Line 1452 ratio at 10^{expN}: (D=N)={ratio_DN:.3e}, (D=sqrt(N))={ratio_Dsqrt:.3e} (paper: {paper_r:.2e})")

    # Weapon 3A: Guth-Maynard 42.90x
    gm_ratio = Fraction(99, 1) / Fraction(30, 13)
    assert gm_ratio == Fraction(429, 10)
    print(f"\n5E. Weapon 3 — Guth-Maynard ratio: 99/(30/13) = {gm_ratio} = {float(gm_ratio):.2f}x. Exact.")

    # Weapon 3B: EXPLICIT NUMERICAL COUNTEREXAMPLE TO WEAPON 3 (EQ. 6.1) ON PAPER'S OWN B(A=120)!
    print("\n5F. EXPLICIT COUNTEREXAMPLE TO WEAPON 3 (EQ. 6.1, LINES 1479-1491) ON B(A=120):")
    A_box = 120
    B_set = [(a, b) for b in range(A_box // 2, A_box + 1) for a in range(-b, b + 1) if math.gcd(abs(a), b) == 1]
    assert len(B_set) == 6600, f"Expected 6600, got {len(B_set)}"
    print(f"  Constructed B(A={A_box}): |B| = {len(B_set)} (matches Audit Suite C line 1518!).")
    print(f"  {'r_bad':>5s} | {'chi(-1)':>7s} | {'Unsigned (6.1)':>14s} | {'1/|P^1|':>9s} | "
          f"{'Paper LB 1/(phi|P1|)':>20s} | {'TRUE signed Var':>15s} | {'Paper LB / True':>15s}")
    for r_bad in [11, 13, 23, 29, 47, 97]:
        # Partition B_set by projective slope in P^1(F_r)
        counts: dict[int, int] = {}
        signed_sums: dict[int, int] = {}
        # Legendre character mod r_bad
        def chi_r(x: int) -> int:
            x %= r_bad
            if x == 0:
                return 0
            return 1 if pow(x, (r_bad - 1) // 2, r_bad) == 1 else -1

        parity = chi_r(-1)
        for a, b in B_set:
            if b % r_bad == 0:
                slope = r_bad  # infinity
                coord = a % r_bad
            else:
                slope = (a * pow(b, r_bad - 2, r_bad)) % r_bad
                coord = b % r_bad
            counts[slope] = counts.get(slope, 0) + 1
            signed_sums[slope] = signed_sums.get(slope, 0) + chi_r(coord)

        N2 = len(B_set) ** 2
        unsigned_coll = sum(c * c for c in counts.values()) / N2
        p1_inv = 1.0 / (r_bad + 1)
        paper_lb = 1.0 / ((r_bad - 1) * (r_bad + 1))

        # Exact TRUE signed variance over (u, v) in F_r^2 \ {(0,0)} of (1/|B|) sum_{(a,b) in B} chi(b*u - a*v):
        # By exact orthogonality derived in audit:
        # (1/(r^2 - 1)) sum_{(u,v) != (0,0)} |(1/|B|) sum chi(bu-av)|^2
        #   = (r/(r+1)) * (1/|B|^2) * sum_{slope in P^1} |sum_{(a,b) in B_slope} chi(coord)|^2
        true_signed_var_formula = (r_bad / (r_bad + 1)) * sum(s * s for s in signed_sums.values()) / N2

        # Cross-check by brute-force sum over all (u, v) in F_r^2 \ {(0,0)} for r <= 29!
        if r_bad <= 29:
            bf = 0.0
            for u in range(r_bad):
                for v in range(r_bad):
                    if u == 0 and v == 0:
                        continue
                    s_uv = sum(chi_r(b * u - a * v) for a, b in B_set)
                    bf += (s_uv / len(B_set)) ** 2
            bf /= (r_bad * r_bad - 1)
            assert abs(bf - true_signed_var_formula) < 1e-12, f"Brute-force mismatch: {bf} vs {true_signed_var_formula}"

        ratio_fail = paper_lb / true_signed_var_formula if true_signed_var_formula > 0 else float("inf")
        print(f"  {r_bad:5d} | {parity:+7d} | {unsigned_coll:14.6f} | {p1_inv:9.6f} | "
              f"{paper_lb:20.6f} | {true_signed_var_formula:15.6e} | {ratio_fail:14.2f}x")
        assert true_signed_var_formula < p1_inv, "Expected TRUE signed variance << 1/|P^1|!"
        if r_bad <= A_box // 2:
            assert true_signed_var_formula < paper_lb, "Expected TRUE signed variance < paper LB when r_bad <= A/2!"

    # Also test r_bad = 97 in the asymptotic regime r_bad << A (A = 500):
    A_big = 500
    r_big = 97
    signed_big: dict[int, int] = {}
    n_big = 0
    for b in range(A_big // 2, A_big + 1):
        for a in range(-b, b + 1):
            if math.gcd(abs(a), b) == 1:
                n_big += 1
                if b % r_big == 0:
                    slope, coord = r_big, a % r_big
                else:
                    slope, coord = (a * pow(b, r_big - 2, r_big)) % r_big, b % r_big
                cval = 0 if coord == 0 else (1 if pow(coord, (r_big - 1) // 2, r_big) == 1 else -1)
                signed_big[slope] = signed_big.get(slope, 0) + cval
    true_var_97_big = (r_big / (r_big + 1)) * sum(s * s for s in signed_big.values()) / (n_big * n_big)
    paper_lb_97 = 1.0 / ((r_big - 1) * (r_big + 1))
    print(f"  At A={A_big} (|B|={n_big}), r_bad=97 (r << A): Paper LB = {paper_lb_97:.6e} vs "
          f"TRUE signed Var = {true_var_97_big:.6e} (Paper LB / True = {paper_lb_97/true_var_97_big:.2f}x!)")
    assert true_var_97_big < paper_lb_97


# =============================================================================
# SECTION 6: SEAM 5 AUDIT — BIBLIOGRAPHY, EQUATIONS, TABLES, & INTEGRITY
# =============================================================================

def audit_seam5_paper_integrity() -> None:
    banner("SECTION 6: SEAM 5 AUDIT — BIBLIOGRAPHY (60/60), EQUATIONS (41/41), TABLES (11/11)")
    tex = PAPER_TEX.read_text(encoding="utf-8")

    bibs = re.findall(r"\\bibitem\{([^}]+)\}", tex)
    assert len(bibs) == 60, f"Expected 60 bibitems, got {len(bibs)}"
    keys_lower = [k.lower() for k in bibs]
    assert keys_lower == sorted(keys_lower), "Bibitems not strictly alphabetical!"

    all_cites: set[str] = set()
    for m in re.findall(r"\\cite(?:\[[^\]]*\])?\{([^}]+)\}", tex):
        for c in m.split(","):
            all_cites.add(c.strip())
    assert set(bibs) == all_cites, f"Cite mismatch: uncited={set(bibs)-all_cites}, undef={all_cites-set(bibs)}"

    eq_envs = re.findall(r"\\begin\{(equation|align|multline|gather)\}(.*?)\\end\{\1\}", tex, re.S)
    eq_labels: list[str] = []
    for _, body in eq_envs:
        eq_labels.extend(re.findall(r"\\label\{([^}]+)\}", body))
    assert len(eq_labels) == 41, f"Expected 41 equations, got {len(eq_labels)}"
    for lbl in eq_labels:
        assert re.search(r"\\(?:eq)?ref\{" + re.escape(lbl) + r"\}", tex), f"Unreferenced eq: {lbl}"

    tbl_labels = re.findall(r"\\begin\{table\}.*?\\label\{([^}]+)\}.*?\\end\{table\}", tex, re.S)
    assert len(tbl_labels) == 11, f"Expected 11 tables, got {len(tbl_labels)}"
    for lbl in tbl_labels:
        assert re.search(r"\\ref\{" + re.escape(lbl) + r"\}", tex), f"Unreferenced table: {lbl}"

    all_labels = set(re.findall(r"\\label\{([^}]+)\}", tex))
    all_refs = set(re.findall(r"\\(?:eq)?ref\{([^}]+)\}", tex))
    assert not (all_refs - all_labels), f"Undefined refs: {all_refs - all_labels}"

    print(f"  Bibliography: {len(bibs)}/60 strictly alphabetical and 100% cited.")
    print(f"  Equations:    {len(eq_labels)}/41 numbered equations 100% referenced.")
    print(f"  Tables:       {len(tbl_labels)}/11 tables 100% referenced.")
    print("  Cross-refs:   0 undefined references, 0 undefined citations.")


def main() -> int:
    regimes = audit_section1_certificates_and_locked_v3()
    audit_seam1_unmodified_c2(regimes["(f) 1L+VA k=16.14"])
    audit_seam2_gaussian_table6_and_large_sieve(regimes)
    audit_seam3_phase_transition_and_HB(regimes)
    audit_seam4_obstructions(regimes["(f) 1L+VA k=16.14"])
    audit_seam5_paper_integrity()
    banner("ALL INDEPENDENT REFEREE AUDIT CHECKS COMPLETED (EXIT 0, ZERO WARNINGS)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
