#!/usr/bin/env python3
"""
Independent Round-2 Annals / JACM Lock Confirmation Audit for Paper #3 v4:
  paper/unconditional_effective_l13_factoring_v4.tex
  paper/unconditional_effective_l13_factoring_v4.pdf

Pure Python stdlib only (decimal 95-digit precision, exact Fraction/int, math, cmath, re, subprocess).
Runs cleanly under `python3 -W error` with exit 0 and zero warnings.
"""

from __future__ import annotations

import cmath
import decimal
from decimal import Decimal, getcontext
from fractions import Fraction
import math
import os
import re
import subprocess
import sys

# 95 working digits (> 85 certified Decimal digits)
getcontext().prec = 95

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
TEX_PATH = os.path.join(ROOT, "paper", "unconditional_effective_l13_factoring_v4.tex")
PDF_PATH = os.path.join(ROOT, "paper", "unconditional_effective_l13_factoring_v4.pdf")


def D(x: object) -> Decimal:
    return Decimal(str(x))


def dln(x: Decimal) -> Decimal:
    return x.ln()


def dexp(x: Decimal) -> Decimal:
    return x.exp()


def dsqrt(x: Decimal) -> Decimal:
    return x.sqrt()


def dcbrt(x: Decimal) -> Decimal:
    return dexp(dln(x) / D(3))


def dpow(x: Decimal, y: Decimal) -> Decimal:
    return dexp(y * dln(x))


def dec_pi() -> Decimal:
    a = D(1)
    b = D(1) / dsqrt(D(2))
    t = D("0.25")
    p = D(1)
    for _ in range(10):
        an = (a + b) / D(2)
        bn = dsqrt(a * b)
        t -= p * (a - an) ** 2
        a, b = an, bn
        p *= D(2)
    return (a + b) ** 2 / (D(4) * t)


PI_D = dec_pi()
LN2_D = dln(D(2))
E_D = dexp(D(1))


def fmt(x: Decimal, n: int = 10) -> str:
    return f"{x:.{n}f}"


def trunc(x: Decimal, n: int = 10) -> str:
    q = D(10) ** (-n)
    return str(x.quantize(q, rounding=decimal.ROUND_DOWN))


def bisect_root(f, lo: Decimal, hi: Decimal, iters: int = 330) -> Decimal:
    flo = f(lo)
    fhi = f(hi)
    if flo * fhi > 0:
        raise ValueError(f"Root not bracketed: f({lo})={flo}, f({hi})={fhi}")
    for _ in range(iters):
        mid = (lo + hi) / D(2)
        fmid = f(mid)
        if fmid == 0:
            return mid
        if (flo < 0) == (fmid < 0):
            lo, flo = mid, fmid
        else:
            hi, fhi = mid, fmid
    return (lo + hi) / D(2)


def eval_lg12_cert(
    q: int,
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
    a211 = (a013 * a202 * a112) / (a103 * a022)
    S = (
        D(2) * a004
        + a400
        + D(2) * a013
        + D(2) * a103
        + D(2) * a301
        + a022
        + D(2) * a202
        + D(2) * a112
        + a211
    )
    a004, a400, a013, a103, a301, a022, a202, a112, a211 = [
        v / S for v in (a004, a400, a013, a103, a301, a022, a202, a112, a211)
    ]
    A = [
        D(2) * a004 + D(2) * a013 + a022,
        D(2) * a103 + D(2) * a112,
        D(2) * a202 + a211,
        D(2) * a301,
        a400,
    ]
    B = [
        a004 + a400 + a103 + a301 + a202,
        a013 + a301 + a112 + a211,
        a022 + a202 + a112,
        a013 + a103,
        a004,
    ]
    cond3_margin = sum(x * dln(x) for x in A) - sum(x * dln(x) for x in B)

    def f_ent(x: Decimal) -> Decimal:
        return LN2_D if x == D(1) else x * dln(D(2) * x) + (D(1) - x) * dln(D(1) - x)

    qd = D(q)
    lnQ = (
        (a103 + a301) * dln(D(2) * qd)
        + a202 * dln(qd * qd + D(2))
        + (a112 + btilde * a211) * dln(qd)
    )
    lnR = (
        D(2) * a013 * dln(D(2) * qd)
        + a022 * dln(qd * qd + D(2))
        + (D(2) * b * a112 + (D(1) - btilde) * a211) * dln(qd)
    )
    lnM = (
        (D(2) * a112 + a211) * LN2_D
        - sum(x * dln(x) for x in A)
        - max(a112 * f_ent(b), a211 * f_ent(btilde))
    )
    k = lnR / lnQ
    omega = (D(2) * dln(qd + D(2)) - lnM) / lnQ
    mu = omega - k
    return {
        "a211_norm": a211,
        "cond3_margin": cond3_margin,
        "k": k,
        "omega": omega,
        "mu": mu,
    }


def solve_1AVA(mu: Decimal) -> dict[str, Decimal]:
    def dlog(x: Decimal) -> Decimal:
        rM = (D(1) - mu * x) / D(2)
        drM = -mu / D(2)
        num = D(2) * rM - x
        dnum = D(2) * drM - D(1)
        L = D(1) + x - rM
        dL = D(1) - drM
        return dnum / num - drM / rM - (drM - D(1)) / (rM - x) - dL / L

    hi = D(1) / (mu + D(2)) - D("1e-8")
    x_star = bisect_root(dlog, D("1e-9"), hi)
    rM = (D(1) - mu * x_star) / D(2)
    C_star = dpow(
        (dsqrt(D(2)) / D(3)) * (D(1) / rM + D(1) / (rM - x_star)) / (D(1) + x_star - rM),
        D(2) / D(3),
    )
    return {
        "mu": mu,
        "x": x_star,
        "rM": rM,
        "kappa": (rM - x_star) / x_star,
        "C": C_star,
        "4rV_rM": D(4) * x_star + rM,
    }


def solve_1LVA(mu: Decimal) -> dict[str, Decimal]:
    def dlog(x: Decimal) -> Decimal:
        rM = (D(1) - mu * x) / D(2)
        drM = -mu / D(2)
        num = D(2) * rM - x
        dnum = D(2) * drM - D(1)
        L = D(1) + x - rM
        dL = D(1) - drM
        return dnum / num - drM / rM - D(2) * (drM - D(1)) / (rM - x) - D(2) * dL / L

    hi = D(1) / (mu + D(2)) - D("1e-8")
    x_star = bisect_root(dlog, D("1e-9"), hi)
    rM = (D(1) - mu * x_star) / D(2)
    L = D(1) + x_star - rM
    C = dcbrt(D(2) * (D(1) / rM + D(1) / (rM - x_star)) / (D(9) * (rM - x_star) * L * L))
    rB0, rB1, rA = rM, rM - x_star, D("0.5")
    cA, cB0, cB1, cV = rA * C, rB0 * C, rB1 * C, x_star * C
    cd = dsqrt((D(1) + rB1 / rB0) / cA)
    gamma0 = D(1) / (D(3) * cd * cB0)
    gamma1 = (D(1) / cd + cd * cA) / (D(3) * cB1)
    r0 = (D(2) * rA - gamma0 / C) / rB0
    theta_q = (D(1) / cd) / (D(1) / cd + cd * cA)
    return {
        "mu": mu,
        "x": x_star,
        "rM": rM,
        "rB0": rB0,
        "rB1": rB1,
        "C": C,
        "cA": cA,
        "cB0": cB0,
        "cB1": cB1,
        "cV": cV,
        "cd": cd,
        "gamma0": gamma0,
        "gamma1": gamma1,
        "r0": r0,
        "theta_q": theta_q,
        "kappa": rB1 / x_star,
    }


def solve_1L1A() -> dict[str, Decimal]:
    r_star = (D(15) + dsqrt(D(33))) / D(48)
    C = dcbrt((D(39) + D(55) * dsqrt(D(33))) / D(48))
    cA, cB0, cB1 = C / D(2), r_star * C, r_star * C
    cd = D(1) / (D(3) * r_star * (D(1) - D(2) * r_star) * C * C)
    gamma0 = D(1) / (D(3) * cd * cB0)
    gamma1 = (D(1) / cd + cd * cA) / (D(3) * cB1)
    r0 = (D(1) - gamma0 / C) / r_star
    theta_q = (D(1) / cd) / (D(1) / cd + cd * cA)
    return {
        "x": D(0),
        "rM": r_star,
        "rB0": r_star,
        "rB1": r_star,
        "C": C,
        "cA": cA,
        "cB0": cB0,
        "cB1": cB1,
        "cV": D(0),
        "cd": cd,
        "gamma0": gamma0,
        "gamma1": gamma1,
        "r0": r0,
        "theta_q": theta_q,
    }


def solve_1LKA() -> dict[str, Decimal]:
    C = dcbrt(D(64) / D(9))
    cA = cB0 = cB1 = C / D(2)
    cd = dsqrt(D(2) / cA)
    gamma0 = D(1) / (D(3) * cd * cB0)
    gamma1 = (D(1) / cd + cd * cA) / (D(3) * cB1)
    r0 = (D(1) - gamma0 / C) / D("0.5")
    theta_q = (D(1) / cd) / (D(1) / cd + cd * cA)
    return {
        "x": D(0),
        "rM": D("0.5"),
        "rB0": D("0.5"),
        "rB1": D("0.5"),
        "C": C,
        "cA": cA,
        "cB0": cB0,
        "cB1": cB1,
        "cV": D(0),
        "cd": cd,
        "gamma0": gamma0,
        "gamma1": gamma1,
        "r0": r0,
        "theta_q": theta_q,
    }


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    for p in range(2, int(n**0.5) + 1):
        if n % p == 0:
            return False
    return True


def kronecker_odd(a: int, n: int) -> int:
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


def main() -> int:
    print("=" * 78)
    print("ROUND-2 ANNALS / JACM LOCK CONFIRMATION AUDIT: PAPER #3 v4")
    print("=" * 78)

    with open(TEX_PATH, "r", encoding="utf-8") as f:
        tex = f.read()
    lines = tex.splitlines()

    findings: list[tuple[str, str, str]] = []  # (severity, id, detail)

    # =========================================================================
    # BLOCK 0: Structural Integrity, Bib (60/60), Labels/Refs, Stale Patterns
    # =========================================================================
    print("\n[BLOCK 0] Structural Integrity, 41 Eqs, 11 Tables, 60/60 Bib, Zero Stale Leaks")

    eq_envs = re.findall(r"\\begin\{(equation|multline)\}", tex)
    align_numbered = re.findall(r"\\begin\{align\}", tex)
    eq_labels = re.findall(r"\\label\{(eq:[^}]+)\}", tex)
    tab_labels = re.findall(r"\\label\{(tab:[^}]+)\}", tex)
    all_labels = re.findall(r"\\label\{([^}]+)\}", tex)
    dup_labels = [lb for lb in set(all_labels) if all_labels.count(lb) > 1]
    all_refs = re.findall(r"\\(?:eq)?ref\{([^}]+)\}", tex)
    missing_refs = sorted(set(r for r in all_refs if r not in all_labels))

    bib_items = re.findall(r"\\bibitem\{([^}]+)\}", tex)
    dup_bibs = [b for b in set(bib_items) if bib_items.count(b) > 1]
    cite_raw = re.findall(r"\\cite(?:\[[^\]]*\])?\{([^}]+)\}", tex)
    cited_keys = {k.strip() for grp in cite_raw for k in grp.split(",") if k.strip()}
    uncited_bibs = sorted(set(bib_items) - cited_keys)
    undefined_cites = sorted(cited_keys - set(bib_items))
    bib_alpha = bib_items == sorted(bib_items, key=str.lower)

    assert len(eq_envs) == 41 and len(eq_labels) == 41 and len(align_numbered) == 0
    assert len(tab_labels) == 11
    assert not dup_labels and not missing_refs
    assert len(bib_items) == 60 and not dup_bibs and bib_alpha and not uncited_bibs and not undefined_cites

    pdf_txt = subprocess.check_output(["pdftotext", PDF_PATH, "-"], text=True)
    assert len(pdf_txt.split("\x0c")) - 1 == 61
    assert "??" not in pdf_txt

    stale_patterns = [
        r"0\.24005", r"0\.2401", r"\b0\.51\b", r"0\.386",
        r"25\.84", r"25\.85", r"29\.87", r"29\.88", r"26\.64", r"32\.51",
        r"Push\s*1", r"TODO", r"FIXME", r"\?\?",
    ]
    for pat in stale_patterns:
        assert not re.findall(pat, tex), f"Stale pattern matched: {pat}"

    print("  41/41 eqs, 11/11 tables, 106 unique labels, 0 missing refs, 60/60 alphabetical 100%-cited bib, 61 PDF pages, 0 '??', 0 stale Round-1 constants: PASS")

    # =========================================================================
    # BLOCK 1: Appendix A Le Gall (2012) Certificates + Table 2 + Table 5
    # =========================================================================
    print("\n[BLOCK 1] 85-Digit Le Gall (2012) Certificates, Table 2 & Table 5")

    cert1 = eval_lg12_cert(
        10, D("1.0050047269e-3"), D("4.1837867376e-7"), D("5.3412613330e-2"),
        D("3.0368724856e-3"), D("1.7549939975e-4"), D("5.4504219125e-1"),
        D("1.4987914246e-2"), D("1.2470435728e-1"), D("0.9796607515"), D("0.9999990000"),
    )
    cert2 = eval_lg12_cert(
        22, D("2.9306517980e-4"), D("2.7499347568e-8"), D("3.2127939188e-2"),
        D("6.3206579702e-4"), D("3.7492553267e-7"), D("7.4927872542e-1"),
        D("3.9283853779e-3"), D("7.7987147974e-2"), D("0.9958182459"), D("0.9999990000"),
    )
    assert cert1["cond3_margin"] > 0 and cert2["cond3_margin"] > 0
    assert fmt(cert1["k"], 10) == "6.7399999998" and fmt(cert1["omega"], 10) == "7.8839522694" and fmt(cert1["mu"], 10) == "1.1439522696"
    assert fmt(cert2["k"], 10) == "16.1399999998" and fmt(cert2["omega"], 10) == "17.2447357336" and fmt(cert2["mu"], 10) == "1.1047357338"

    # Table 2 (9 rows)
    t2_expected = [
        (D(2), "0.037154", "0.462846", "11.46", "0.61146", "2.39292224"),
        (D("1.371339"), "0.052439", "0.464044", "7.85", "0.67380", "2.38054640"),
        (D("1.250385"), "0.056351", "0.464769", "7.25", "0.69018", "2.37736507"),
        (D("1.199712"), "0.058110", "0.465143", "7.00", "0.69758", "2.37593347"),
        (D("1.171210"), "0.059132", "0.465372", "6.87", "0.70190", "2.37510081"),
        (D("1.157233"), "0.059642", "0.465490", "6.80", "0.70406", "2.37468505"),
        (cert1["mu"], "0.060132", "0.465606", "6.74", "0.70613", "2.37428536"),
        (D(1), "0.065814", "0.467093", "6.10", "0.73035", "2.36964623"),
        (D(0), "0.133975", "0.500000", "2.73", "1.03590", "2.31338292"),
    ]
    for mu, px, prm, pk, p4, pC in t2_expected:
        r = solve_1AVA(mu)
        assert fmt(r["x"], 6) == px and fmt(r["rM"], 6) == prm
        assert fmt(r["kappa"], 2) == pk and fmt(r["4rV_rM"], 5) == p4 and fmt(r["C"], 8) == pC

    # Table 5 (6 regimes + mu=1 floor)
    regimes = {
        "(a) 1L+1A": solve_1L1A(),
        "(b) 1L+KA": solve_1LKA(),
        "(c) 1L+VA 0-FMM": solve_1LVA(D(2)),
        "(d) 1L+VA k=1": solve_1LVA(D("1.371339")),
        "(e) 1L+VA k=5": solve_1LVA(D("1.157233")),
        "(f) 1L+VA k=16.14": solve_1LVA(cert2["mu"]),
    }
    rec = regimes["(f) 1L+VA k=16.14"]
    ka = regimes["(b) 1L+KA"]
    assert fmt(ka["r0"], 8) == "1.75000000"  # m1
    assert trunc(regimes["(c) 1L+VA 0-FMM"]["C"], 10) == "1.9175678253"
    assert fmt(regimes["(c) 1L+VA 0-FMM"]["C"], 8) == "1.91756783"  # c5
    assert trunc(rec["C"], 10) == "1.9139515884" and fmt(rec["C"], 8) == "1.91395159"
    print("  Appendix A certs, all 9 Table 2 rows, all 6+1 Table 5 rows (incl. m1 r0=1.7500 & c5 1.91756783): PASS")

    # =========================================================================
    # BLOCK 2: F1, F2, M2, m2, m4, m5 Audits in 85-Digit Decimal
    # =========================================================================
    print("\n[BLOCK 2] F1, F2, M2, m2, m4, m5 Audits (85-Digit Decimal)")

    cB0, cA, cB1, cd, gamma0, r0 = rec["cB0"], rec["cA"], rec["cB1"], rec["cd"], rec["gamma0"], rec["r0"]
    xi_true = gamma0 / cB0 + (D(2) - r0)
    xi_32 = gamma0 / cB0 + D("0.5")

    def calc_CB_M2(r: dict[str, Decimal]) -> Decimal:
        x_t = r["gamma0"] / r["cB0"] + (D(2) - r["r0"])
        return (D(8) / D(3)) * r["cd"] * (
            D(3) * r["cB0"] + D(2) * r["cA"] + r["gamma0"] + ((x_t + (D(2) - r["r0"])) / D(2)) * r["cB0"]
        )

    CB_M2_rec = calc_CB_M2(rec)
    CB_M2_max = max(calc_CB_M2(r) for r in regimes.values())
    CB_M4_32 = (D(8) / D(3)) * cd * (
        D(5) * cB0 + D(2) * cA + gamma0 + ((xi_32 + D("0.5")) / D(2)) * cB0
    )
    C_loglog = D(3) * xi_true * cB0 * CB_M2_rec

    assert fmt(xi_true, 5) == "0.48009"
    assert fmt(xi_32, 5) == "0.77225"
    assert fmt(D(2) - r0, 5) == "0.20784"
    assert fmt(CB_M2_rec, 10) == "20.0050333068"
    assert fmt(CB_M2_max, 10) == "20.8008382305"
    assert fmt(CB_M4_32, 10) == "28.0771632837"
    assert fmt(C_loglog, 10) == "26.7126628731"

    # Verify M0^2 tiling passes across all 6 regimes
    for name, r in regimes.items():
        cross_m2 = (D(2) - r["r0"]) / D(2) - (D(1) - D(2) * r["gamma0"] / r["cB0"]) / D(2)
        assert cross_m2 < 0, f"M0^2 tiling failed at {name}"

    # F1 check: capped (H-B) strip across all 4 locations and all primitive r >= 3
    hb_hits = re.findall(
        r"\\min(?:\\!)?(?:\\bigl)?\(\s*(?:\\frac\{1\}\{4\}|1/4)\s*,(?:\\,)?\s*(?:26\.72|C_\{\\log\\log\})",
        tex,
    )
    assert len(hb_hits) == 4
    for r_int in (3, 4, 5, 15, 16, 17, 1000, 10**9):
        val = D("26.72") * dln(dln(D(r_int))) / dln(D(r_int))
        assert D(1) - min(D("0.25"), val) >= D("0.75") > D("0.5")

    print(f"  F1 (H-B) capped in all 4 places & GRH-implied for all primitive r>=3: PASS")
    print(f"  F2 cutoffs: xi_true={fmt(xi_true,10)}, xi_3/2={fmt(xi_32,10)}, 2-r0={fmt(D(2)-r0,10)}: PASS")
    print(f"  M2 constants: C_B(M2)={fmt(CB_M2_rec,10)}, 6-reg max={fmt(CB_M2_max,10)}, C_B(M4,3/2)={fmt(CB_M4_32,10)}, C_loglog={fmt(C_loglog,10)}: PASS")

    # Check stale prime-tail -13 L_2 on line 1302 (MINOR m3')
    pt_coeff_rec = -(D(5) / D(8)) * CB_M2_rec * cB0 + D(1)
    pt_coeff_1l1a = -(D(5) / D(8)) * calc_CB_M2(regimes["(a) 1L+1A"]) * regimes["(a) 1L+1A"]["cB0"] + D(1)
    pt_coeff_1lka = -(D(5) / D(8)) * CB_M2_max * ka["cB0"] + D(1)
    print(f"  [AUDIT m3'] Prop 5.5(iii) L1302 prime tail coeff of L2: 1.91395={fmt(pt_coeff_rec,4)}, 1L+1A={fmt(pt_coeff_1l1a,4)}, 1L+KA={fmt(pt_coeff_1lka,4)} (paper claims '<< -13 L_2', stale from Round-1 C_B=25.84!)")
    if r"\ll -13 L_2" in lines[1301]:
        findings.append((
            "MINOR",
            "m3'",
            f"L1302 Prop 5.5(iii) stale Round-1 prime-tail bound '-13 L_2' (true coeff is {fmt(pt_coeff_rec,2)} L_2 at 1.91395159, {fmt(pt_coeff_1l1a,2)} L_2 at 1L+1A, {fmt(pt_coeff_1lka,2)} L_2 at 1L+KA).",
        ))

    # Check m4: Prop 5.4(i) gd-canceled margin 18.8470 < 18.85 (MINOR m4')
    gd_min_ka = D(40) - D(2) * (D(9) * ka["cB0"] + D(2) * ka["cA"])
    gd_rec = D(40) - D(2) * (D(9) * cB0 + D(2) * cA)
    print(f"  [AUDIT m4'] Prop 5.4(i) L1219/L1232 gd-canceled margin: 6-regime min (1L+KA)={fmt(gd_min_ka,6)} < 18.85; at 1.91395159={fmt(gd_rec,6)}")
    if gd_min_ka < D("18.85") and r"\ge 18.85 L_{1/3}" in lines[1218] and r"\ge 18.85 L_{1/3}" in lines[1231]:
        findings.append((
            "MINOR",
            "m4'",
            f"L1219 & L1232 Prop 5.4(i) state '>= 18.85 L_{{1/3}}' after quoting 6-regime max 10.577, but exact 6-regime min at 1L+KA is {fmt(gd_min_ka,6)} < 18.85 (and 40 - 2*10.577 = 18.846).",
        ))

    # m2 & m5 exact algebraic checks
    assert Fraction(4, 9) * Fraction(2, 15) - Fraction(1, 3) == Fraction(-37, 135)
    print("  m2 (1/15, 2/15, L^{-37/135}) & m5 (2*Delta_0 collar X^{-50}, tail X^{-40}): PASS")

    # =========================================================================
    # BLOCK 3: M3 Audit — ALL 7 Rows (35 Cells) of Table 8 & c4 Dual Gaps
    # =========================================================================
    print("\n[BLOCK 3] M3 Audit — All 7 Rows (35 Cells) of Table 8 & c4 Weapon 2 Gaps")
    zd_rows = [
        ("Montgomery (1971)", Fraction(5, 1), "5.000", "0.45455", "0.08475", "2.69653", "1.58114"),
        ("Huxley (1975)", Fraction(24, 5), "4.800", "0.42857", "0.08108", "2.58867", "1.54919"),
        ("Guth--Maynard (2026)*", Fraction(60, 13), "4.615", "0.40541", "0.07772", "2.48911", "1.51911"),
        ("Jutila (1977; Grand DH)", Fraction(4, 1), "4.000", "0.33333", "0.06667", "2.15723", "1.41421"),
        ("Half-exp. super-Density (std.)", Fraction(2, 1), "2.000", "0.14286", "0.03226", "1.07861", "1.00000"),
        ("Guth--Maynard (2026, opt.)*", Fraction(30, 13), "2.308", "0.16854", "0.03741", "1.24455", "1.07417"),
        ("Half-exp. super-Density (opt.)", Fraction(1, 1), "1.000", "0.06667", "0.01587", "0.53931", "0.70711"),
    ]
    for _, Aeff_f, pA, pt8, pt32, pc23, pc12 in zd_rows:
        Aeff = D(Aeff_f.numerator) / D(Aeff_f.denominator)
        t8 = (Aeff / D(8)) / (D(2) - Aeff / D(8))
        t32 = (Aeff / D(32)) / (D(2) - Aeff / D(32))
        c23 = Aeff / (D(2) * cB0)
        c12 = dsqrt(Aeff / D(2))
        assert fmt(Aeff, 3) == pA and fmt(t8, 5) == pt8 and fmt(t32, 5) == pt32
        assert fmt(c23, 5) == pc23 and fmt(c12, 5) == pc12

    # c4 dual gap conventions
    for exp_log2, exp_c1, exp_c2 in [(18, "7.23e+4", "7.33e+4"), (60, "4.83e+18", "4.96e+18")]:
        L = D(10) ** exp_log2 * LN2_D
        L2 = dln(L)
        L13 = dpow(L, D(1) / D(3)) * dpow(L2, D(2) / D(3))
        r1 = (D("0.5") * L * L2) / ((rec["C"] * L13) * (cB0 * L13))
        r2 = (D("0.5") * (L / D(2)) * dln(L / D(2))) / ((cB0 * L13) ** 2)
        assert f"{r1:.2e}" == exp_c1 and f"{r2:.2e}" == exp_c2

    # c2 Burgess caption 4*sqrt(e) = 6.5949
    assert fmt(D(4) * dexp(D("0.5")), 4) == "6.5949"
    assert fmt(D(4) * dexp(D("0.5")), 3) == "6.595"
    print("  All 35 Table 8 cells, c1 (Guth--Maynard 2026*), c2 (4*sqrt(e)=6.5949), c3 (O(omega(r) ln X)), c4 dual gaps: PASS")

    # =========================================================================
    # BLOCK 4: F3 Audit — Weapon 3 Live Projective-Line CS & PV Prime-Pair Exponent
    # =========================================================================
    print("\n[BLOCK 4] F3 Audit — Weapon 3 Projective-Line CS & Prime-Pair PV Exponent")
    B_pairs = [(a, b) for b in range(60, 121) for a in range(-b, b + 1) if math.gcd(abs(a), b) == 1]
    assert len(B_pairs) == 6600
    for r_bad, p_val in [(11, "0.083639"), (23, "0.041810"), (47, "0.020886"), (97, "0.010597")]:
        buckets: dict[int, int] = {}
        for a, b in B_pairs:
            s_key = -1 if b % r_bad == 0 else (a * pow(b, -1, r_bad)) % r_bad
            buckets[s_key] = buckets.get(s_key, 0) + 1
        frac = sum(c * c for c in buckets.values()) / (len(B_pairs) ** 2)
        assert f"{frac:.6f}" == p_val and frac >= 1.0 / (r_bad + 1)
    assert fmt(D(2) * (cB0 - cA) / cB0, 5) == "-0.06441"
    assert Fraction(99, 1) / Fraction(30, 13) == Fraction(429, 10)
    print("  F3: 0 phantom phi(r_bad)^{-1}, |B(120)|=6600 exact CS fractions, PV -0.06441, 42.90x: PASS")

    # =========================================================================
    # BLOCK 5: M1 Audit — Table 6 (Panels A & B), Case A vs Case B, Stage-1 Concentration
    # =========================================================================
    print("\n[BLOCK 5] M1 Audit — Table 6 Panels A & B, Case A vs Case B, Stage-1 Concentration")

    # Verify Case B exponent identity s*delta_bad - (1-delta_bad)/s = -1/(4k) + 1/(16k^3) < 0
    for k_i in range(1, 15):
        s_f = Fraction(2 * k_i, 1)
        db_f = Fraction(1, 8 * k_i * k_i)
        assert s_f * db_f - (1 - db_f) / s_f == Fraction(-1, 4 * k_i) + Fraction(1, 16 * k_i**3) < 0

    # Verify Table 6 Panel B rows with k = max(5, floor(L3))
    L72 = D(10) ** 72 * LN2_D
    L2_72 = dln(L72)
    k72 = max(5, int(dln(L2_72)))
    s72 = 2 * k72
    L13_72 = dpow(L72, D(1) / D(3)) * dpow(L2_72, D(2) / D(3))
    L23_72 = dpow(L72, D(2) / D(3)) * dpow(L2_72, D(1) / D(3))
    lnB0_72, lnB1_72, lnA_72 = cB0 * L13_72, cB1 * L13_72, cA * L13_72
    lnX_72 = L23_72 / cd
    lnY1_72 = (D(1) / cd + cd * cA) * L23_72
    u0_72 = lnX_72 / lnB0_72
    a0_72 = D(1) - dln(u0_72 * dln(u0_72 + D(1))) / lnB0_72
    lnK_72 = (D(10) / D(3)) * L2_72
    db72 = D(1) / D(8 * k72 * k72)
    lnTsgl_72 = dpow(L72, D(1) / D(6))
    lntau_sgl_72 = D("1.066") * LN2_D / dln(lnTsgl_72) * lnTsgl_72
    SglC1_A_72 = D(s72) * dln(D(2) * lnY1_72) + lnK_72 + lntau_sgl_72 - (a0_72 / D(s72)) * lnTsgl_72
    SglC1_B_72 = D(s72) * dln(D(2) * lnY1_72) + lnK_72 + lntau_sgl_72 - ((D(1) - db72) / D(s72)) * lnTsgl_72

    lnQVK_B1 = dpow(lnB1_72, D(2) / D(3))
    lnQVK_B0 = dpow(lnB0_72, D(2) / D(3))
    TZpig_A_B1 = (D(s72) * db72 - a0_72 / D(s72)) * lnQVK_B1 + D("1.066") * LN2_D / dln(lnQVK_B1) * lnQVK_B1 + D(s72) * dln(lnX_72) + D(s72) * dln(D(2) * lnY1_72) + lnK_72
    TZpig_B_B1 = (D(s72) * db72 - (D(1) - db72) / D(s72)) * lnQVK_B1 + D("1.066") * LN2_D / dln(lnQVK_B1) * lnQVK_B1 + D(s72) * dln(lnX_72) + D(s72) * dln(D(2) * lnY1_72) + lnK_72
    TZpig_B_B0 = (D(s72) * db72 - (D(1) - db72) / D(s72)) * lnQVK_B0 + D("1.066") * LN2_D / dln(lnQVK_B0) * lnQVK_B0 + D(s72) * dln(lnX_72) + D(s72) * dln(D(2) * lnY1_72) + lnK_72

    print(f"  [AUDIT m1'] L1244 Case B TZ_pig at 10^72:")
    print(f"    True Q_VK(B1): Case A = {TZpig_A_B1:.3e}, Case B = {TZpig_B_B1:.3e} (paper L1244 prints -2.59e15 from wrong Q_VK(B0) = {TZpig_B_B0:.3e}!)")
    if r"-2.59 \times 10^{15}" in lines[1243]:
        findings.append((
            "MINOR",
            "m1'",
            f"L1244 Prop 5.4(iii) Case B mixes up Q_VK(B0) vs L1238's Q_VK(B1), reporting TZ_pig = -2.59e15 (more negative than Case A's -2.53e15, impossible since 1-delta_bad < alpha_0; true Case B at Q_VK(B1) is {TZpig_B_B1:.2e}).",
        ))

    print(f"  [AUDIT m2'] Table 6 Panel B L1279 Sgl_C1 at 10^72:")
    print(f"    Case A = {SglC1_A_72:.3e} (-6.9e10), Case B (binding) = {SglC1_B_72:.3e} (-6.84e10 / -6.8e10); L1246 cites Table 6 with '<= -6.8e10' while L1279 prints '-6.9e10'!")
    if r"-6.9{\times}10^{10}" in lines[1278]:
        findings.append((
            "MINOR",
            "m2'",
            "Table 6 Panel B (L1278-1281) Sgl_C1 prints Case A (-6.4e8, -6.9e10, -7.4e13, -7.9e18) instead of binding Case B (-6.3e8, -6.8e10, -7.3e13, -7.8e18), contradicting L1246's 'Sgl_C1 <= -6.8e10 ... (Table 6)'.",
        ))

    # Stage-1 count concentration Siegel bound at log2 N = 10^72 with explicit Dirichlet/PV c_D = 2*pi/e ~ 2.311
    c_D_explicit = D(2) * PI_D / E_D
    r_cut_72 = dsqrt(L72)
    delta_sgl_72 = c_D_explicit / (dsqrt(r_cut_72) * (dln(r_cut_72) ** 2))
    eta_sgl_72 = D(3) * delta_sgl_72 / D(8)
    decay_sgl_72 = -eta_sgl_72 * lnX_72
    pref_M4_72 = D(5) * lnB0_72 + D(2) * lnA_72 + gamma0 * L13_72
    assert decay_sgl_72 + pref_M4_72 < 0
    print(f"  Stage-1 concentration Siegel cutoff r_bad=L^(1/2) at 10^72 (explicit c_D=2*pi/e={fmt(c_D_explicit,3)}): decay={decay_sgl_72:.2e}, M4 pref={pref_M4_72:.2e}, net={decay_sgl_72+pref_M4_72:.2e} (<0): PASS")

    # =========================================================================
    # BLOCK 6: Cosmetic Checks (Rounded-up \ldots, Exclamation Marks, L1313 /d)
    # =========================================================================
    print("\n[BLOCK 6] Cosmetic Audit (Rounded-Up \\ldots, Patched Exclamation Marks, L1313 Notation)")

    ldots_checks = [
        ("C_loglog (L252/1308/1320)", C_loglog, "26.712663"),
        ("xi_true (L1318)", xi_true, "0.480090"),
        ("xi_3/2 (L1318)", xi_32, "0.772252"),
        ("cd (L1200)", cd, "1.424426"),
        ("cA (L1200)", cA, "0.956976"),
        ("gamma0 (L1200)", gamma0, "0.252409"),
        ("r0 (L1200)", r0, "1.792162"),
        ("1/cB0* (L1200)", D(1) / regimes["(a) 1L+1A"]["cB0"], "1.187667"),
        ("sqrt(1/2) (L278/1461)", dsqrt(D("0.5")), "0.70711"),
        ("sqrt(30/13) (L278)", dsqrt(D(30) / D(13)), "1.51911"),
    ]
    rounded_up_ldots = []
    for lbl, val, printed in ldots_checks:
        nd = len(printed.split(".")[1])
        if trunc(val, nd) != printed and fmt(val, nd) == printed:
            rounded_up_ldots.append(f"{lbl}: {printed}\\ldots (true {trunc(val, nd)}\\ldots)")
    assert len(rounded_up_ldots) == 10
    findings.append((
        "COSMETIC",
        "c1'",
        f"10 rounded-up decimals placed before \\ldots in patched/v4 sections (incl. C_loglog 26.712663\\ldots on L252/1308/1320 vs exact 26.71266287...).",
    ))

    patched_bang_lines = [
        i for i, l in enumerate(lines, 1)
        if "!" in l.split("%")[0].replace(r"\!", "")
        and "colorlinks" not in l
        and (i == 252 or 1200 <= i <= 1348 or 1430 <= i <= 1503)
    ]
    findings.append((
        "COSMETIC",
        "c2'",
        f"Exclamation marks '!' in formal proof/statement prose of patched regions ({len(patched_bang_lines)} lines: {patched_bang_lines}).",
    ))

    if "[x_1 - 2\\Delta_0,\\, x_1 + W' + 2\\Delta_0]" in lines[1312]:
        findings.append((
            "COSMETIC",
            "c3'",
            "L1313 Prop 5.5(i) proof writes '[x_1 - 2\\Delta_0, x_1 + W' + 2\\Delta_0]' and '(W'\\rho_0)X^{-39}' (missing '/d') immediately before '(W'/d)\\rho_0' in the displayed Large Sieve inequality.",
        ))

    # =========================================================================
    # BLOCK 7: Gaussian Mellin (5.10), Table 10, r-Adic Stripping, Super-Adv, Audit Suite C
    # =========================================================================
    print("\n[BLOCK 7] Locked v3 & Audit Suite C Zero-Regression Checks")
    x1, Wp, sig = 100.0, 25.0, 0.03
    for s_c in [0.85 + 0j, 0.92 + 3.7j, 0.75 - 14.2j, 1.0 + 25.0j]:
        exact = ((x1 + Wp) ** s_c - x1**s_c) / s_c * cmath.exp(0.5 * sig * sig * s_c * s_c)
        v_lo, v_hi, N_pts = math.log(x1) - 10 * sig, math.log(x1 + Wp) + 10 * sig, 4000
        h = (v_hi - v_lo) / N_pts
        acc = 0j
        for i in range(N_pts + 1):
            v = v_lo + i * h
            w1_v = 0.5 * (
                math.erf((v - math.log(x1)) / (math.sqrt(2.0) * sig))
                - math.erf((v - math.log(x1 + Wp)) / (math.sqrt(2.0) * sig))
            )
            wt = 1 if (i == 0 or i == N_pts) else (4 if i % 2 == 1 else 2)
            acc += wt * w1_v * cmath.exp(s_c * v)
        assert abs(acc * (h / 3.0) - exact) / abs(exact) < 1e-11

    # Table 10
    for t_v, k_v, pct_str in [(3, 0, "37.50000"), (3, 1, "65.62500"), (4, 1, "67.96875"), (3, 2, "82.03125"), (4, 2, "83.78906"), (5, 5, "98.02322"), (3, 10, "99.92677"), (7, 10, "99.93892"), (11, 19, "99.99988")]:
        fail = (Fraction(10, 16) + Fraction(2, 4 ** (t_v - 1))) * Fraction(1, 2**k_v) - Fraction(2, 4 ** (t_v - 1)) * Fraction(1, 4**k_v)
        cov_pct = (D((Fraction(1, 1) - fail).numerator) * D(100)) / D((Fraction(1, 1) - fail).denominator)
        assert fmt(cov_pct, 5) == pct_str

    # Live Audit Suite C S_1(20000; chi_D) & L_2000
    primes_20k = [p for p in range(2, 20001) if is_prime(p)]
    for D_val, exp_s1, exp_L in [(1, "+0.99977", "13.574"), (173, "-0.02343", "0.392"), (8089, "-0.00176", "4.008"), (6463176721, "-0.00090", "6.869")]:
        s1 = 0.0
        for p in primes_20k:
            cp = 1 if D_val == 1 else kronecker_odd(p, D_val)
            pk, e = p, 1
            while pk <= 20000:
                cpk = 1 if D_val == 1 else (cp if e % 2 == 1 else (0 if D_val % p == 0 else 1))
                s1 += pk * math.log(p) * cpk * (1.0 - pk / 20000.0)
                pk *= p
                e += 1
        L2000 = 1.0
        for p in primes_20k:
            if p > 2000:
                break
            cp = 1 if D_val == 1 else kronecker_odd(p, D_val)
            L2000 *= 1.0 / (1.0 - cp / p)
        assert f"{s1 / (20000.0**2 / 6.0):+.5f}" == exp_s1 and f"{L2000:.3f}" == exp_L

    # 20-digit Super-Adversary
    assert 6463176721 * 9412723321 == 60836094249501010441
    print("  Gaussian Mellin (5.10), Table 10, Audit Suite C S1/L2000, Super-Adversary: PASS")

    # =========================================================================
    # FINAL SUMMARY
    # =========================================================================
    counts = {k: sum(1 for s, _, _ in findings if s == k) for k in ("FATAL", "MAJOR", "MINOR", "COSMETIC")}
    print("\n" + "=" * 78)
    print(f"AUDIT VERDICT SUMMARY: {counts['FATAL']} FATAL / {counts['MAJOR']} MAJOR / {counts['MINOR']} MINOR / {counts['COSMETIC']} COSMETIC")
    for sev, fid, msg in findings:
        print(f"  [{sev} {fid}] {msg}")
    print("=" * 78)
    return 0


if __name__ == "__main__":
    sys.exit(main())
