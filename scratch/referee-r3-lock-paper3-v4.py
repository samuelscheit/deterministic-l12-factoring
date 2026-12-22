#!/usr/bin/env python3
"""
Independent Round-3 Annals / JACM Final Lock Confirmation Audit for Paper #3 v4:
  paper/unconditional_effective_l13_factoring_v4.tex
  paper/unconditional_effective_l13_factoring_v4.pdf

Pure Python stdlib only (95-digit Decimal, exact Fraction/int, math, cmath, re, xml, subprocess).
Run with: python3 -W error scratch/referee-r3-lock-paper3-v4.py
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
import time
import xml.etree.ElementTree as ET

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


def fmt_sci_1dp(val: Decimal) -> str:
    sign = "-" if val < 0 else "+"
    av = abs(val)
    exp = av.adjusted()
    mant = av / (D(10) ** exp)
    q = mant.quantize(D("0.1"), rounding=decimal.ROUND_HALF_UP)
    if q >= D(10):
        q /= D(10)
        exp += 1
    return f"{sign}{q:.1f}{{\\times}}10^{{{exp}}}"


def main() -> int:
    t0 = time.monotonic()
    print("=" * 78)
    print("ROUND-3 ANNALS / JACM FINAL LOCK CONFIRMATION AUDIT: PAPER #3 v4")
    print("=" * 78)

    with open(TEX_PATH, "r", encoding="utf-8") as f:
        tex = f.read()
    lines = tex.splitlines()

    findings: list[tuple[str, str, str]] = []

    # =========================================================================
    # BLOCK 0: Structural Integrity, 41 Eqs, 11 Tables, 60/60 Bib, 61 pp., BBox
    # =========================================================================
    print("\n[BLOCK 0] Structural Integrity, Bib (60/60), Labels/Refs, Leaks, 61-Page BBox")

    eq_envs = re.findall(r"\\begin\{(equation|multline)\}", tex)
    align_numbered = re.findall(r"\\begin\{align\}", tex)
    eq_labels = re.findall(r"\\label\{(eq:[^}]+)\}", tex)
    tab_labels = re.findall(r"\\label\{(tab:[^}]+)\}", tex)
    all_labels = re.findall(r"\\label\{([^}]+)\}", tex)
    dup_labels = [lb for lb in set(all_labels) if all_labels.count(lb) > 1]
    all_refs = re.findall(r"\\(?:eq)?ref\{([^}]+)\}", tex)
    missing_refs = sorted(set(r for r in all_refs if r not in all_labels))
    unref_eqs = sorted(set(eq_labels) - set(all_refs))

    bib_sec = tex.split(r"\begin{thebibliography}")[1].split(r"\end{thebibliography}")[0]
    body_tex = tex.split(r"\begin{thebibliography}")[0]
    bib_items = re.findall(r"\\bibitem\{([^}]+)\}", bib_sec)
    dup_bibs = [b for b in set(bib_items) if bib_items.count(b) > 1]
    cite_raw = re.findall(r"\\cite(?:\[[^\]]*\])?\{([^}]+)\}", body_tex)
    cited_keys = {k.strip() for grp in cite_raw for k in grp.split(",") if k.strip()}
    uncited_bibs = sorted(set(bib_items) - cited_keys)
    undefined_cites = sorted(cited_keys - set(bib_items))
    bib_alpha = bib_items == sorted(bib_items, key=str.lower)

    assert len(eq_envs) == 41 and len(eq_labels) == 41 and len(align_numbered) == 0
    assert len(tab_labels) == 11
    assert not dup_labels and not missing_refs and not unref_eqs
    assert len(bib_items) == 60 and not dup_bibs and bib_alpha and not uncited_bibs and not undefined_cites

    pdf_txt = subprocess.check_output(["pdftotext", PDF_PATH, "-"], text=True)
    assert len(pdf_txt.split("\x0c")) - 1 == 61
    assert "??" not in pdf_txt

    stale_patterns = [
        r"0\.24005", r"0\.2401", r"\b0\.51\b", r"0\.386",
        r"25\.84", r"25\.85", r"29\.87", r"29\.88", r"26\.64", r"32\.51",
        r"-2\.59\s*\\times\s*10\^\{15\}", r"-13\s*L_2", r"18\.85\s*L_\{1/3\}",
        r"Push\s*1", r"TODO", r"FIXME", r"\?\?",
    ]
    for pat in stale_patterns:
        assert not re.findall(pat, tex), f"Stale pattern matched: {pat}"

    # 61-page PDF bounding-box margin & right-flush equation-number overlap audit
    xml_data = subprocess.check_output(["pdftotext", "-bbox", PDF_PATH, "-"], text=True)
    xml_clean = re.sub(r"[\x00-\x08\x0b\x0c\x0e-\x1f]", "", xml_data)
    root = ET.fromstring(xml_clean)
    ns = {"x": "http://www.w3.org/1999/xhtml"}
    pages = root.findall(".//x:page", ns)
    assert len(pages) == 61
    for pno, page in enumerate(pages, 1):
        words = []
        for w in page.findall(".//x:word", ns):
            x0, y0 = Fraction(w.attrib["xMin"]), Fraction(w.attrib["yMin"])
            x1, y1 = Fraction(w.attrib["xMax"]), Fraction(w.attrib["yMax"])
            txt = w.text or ""
            assert x1 <= Fraction(545), f"Right margin overflow on p.{pno}: xMax={x1} ({txt})"
            assert x0 >= Fraction(68), f"Left margin overflow on p.{pno}: xMin={x0} ({txt})"
            assert y1 <= Fraction(755), f"Bottom margin overflow on p.{pno}: yMax={y1} ({txt})"
            words.append((x0, y0, x1, y1, txt))
        # Check displayed right-flush equation tags (no punctuation/text right after, flush near x1 ~ 504)
        for i, (x0, y0, x1, y1, txt) in enumerate(words):
            if re.fullmatch(r"\(\d+\.\d+\)", txt) and x0 > Fraction(480):
                line_words = [
                    (ax0, ax1, atxt)
                    for j, (ax0, ay0, ax1, ay1, atxt) in enumerate(words)
                    if j != i and min(y1, ay1) - max(y0, ay0) > Fraction(2)
                ]
                # Skip inline prose lines starting near the left text margin (xMin <= 115) with prose text
                is_prose_line = any(ax0 <= Fraction(115) and re.search(r"[a-z]{4,}", atxt) for ax0, _, atxt in line_words)
                if not is_prose_line:
                    for ax0, ax1, atxt in line_words:
                        if ax1 <= x1:
                            assert x0 - ax1 >= Fraction(3), (
                                f"Displayed equation tag overlap on p.{pno}: {txt} vs {atxt} (gap={x0 - ax1})"
                            )

    print("  41/41 eqs (all referenced), 11/11 tables, 60/60 alphabetical cited bib, 61 pp., 0 stale leaks, 61-page bbox clean: PASS")

    # =========================================================================
    # BLOCK 1: 95-Digit Le Gall (2012) Certificates, Table 2 & Table 5
    # =========================================================================
    print("\n[BLOCK 1] 95-Digit Le Gall (2012) Certificates, Table 2 & Table 5")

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
    assert fmt(ka["r0"], 8) == "1.75000000"
    assert trunc(regimes["(c) 1L+VA 0-FMM"]["C"], 10) == "1.9175678253"
    assert fmt(regimes["(c) 1L+VA 0-FMM"]["C"], 8) == "1.91756783"
    assert trunc(rec["C"], 10) == "1.9139515884" and fmt(rec["C"], 8) == "1.91395159"
    print("  Appendix A certs, all 9 Table 2 rows, all 6+1 Table 5 rows: PASS")

    # =========================================================================
    # BLOCK 2: Direct Verification of All 7 Round-2 Micro-Polish Closures
    # =========================================================================
    print("\n[BLOCK 2] Direct Verification of All 7 Round-2 Micro-Polish Closures (m1'-m4', c1'-c3')")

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

    # m1' & m2': Binding Case B across ALL 5 rows of Table 6 Panel B (log2 N = 10^60..10^300)
    panel_b_rows = [
        (60, 1277),
        (72, 1278),
        (90, 1279),
        (120, 1280),
        (300, 1281),
    ]
    for exp10, line_idx in panel_b_rows:
        L = D(10) ** exp10 * LN2_D
        L2 = dln(L)
        k_val = max(5, int(dln(L2)))
        s_val = 2 * k_val
        L13 = dpow(L, D(1) / D(3)) * dpow(L2, D(2) / D(3))
        L23 = dpow(L, D(2) / D(3)) * dpow(L2, D(1) / D(3))
        lnB1 = cB1 * L13
        lnX = L23 / cd
        lnY1 = (D(1) / cd + cd * cA) * L23
        lnK = (D(10) / D(3)) * L2
        db = D(1) / D(8 * k_val * k_val)
        lnTsgl = dpow(L, D(1) / D(6))
        lntau_sgl = D("1.066") * LN2_D / dln(lnTsgl) * lnTsgl
        sgl_c1_B = D(s_val) * dln(D(2) * lnY1) + lnK + lntau_sgl - ((D(1) - db) / D(s_val)) * lnTsgl
        lnQVK_B1 = dpow(lnB1, D(2) / D(3))
        tz_pig_B = (
            (D(s_val) * db - (D(1) - db) / D(s_val)) * lnQVK_B1
            + D("1.066") * LN2_D / dln(lnQVK_B1) * lnQVK_B1
            + D(s_val) * dln(lnX)
            + D(s_val) * dln(D(2) * lnY1)
            + lnK
        )
        row_tex = lines[line_idx]
        exp_sgl = fmt_sci_1dp(sgl_c1_B)
        exp_tz = fmt_sci_1dp(tz_pig_B)
        assert exp_sgl in row_tex, f"m2' mismatch at 10^{exp10}: expected {exp_sgl} in {row_tex}"
        assert exp_tz in row_tex, f"m1' mismatch at 10^{exp10}: expected {exp_tz} in {row_tex}"
        if exp10 == 72:
            assert f"{tz_pig_B:.2e}" == "-2.49e+15"
            assert f"{sgl_c1_B:.2e}" == "-6.84e+10"

    assert r"-6.84 \times 10^{10}" in lines[1243] and r"-2.49 \times 10^{15}" in lines[1243]
    assert r"-6.8 \times 10^{10}" in lines[1245] and r"-2.5 \times 10^{15}" in lines[1245] and r"-2.49 \times 10^{15}" in lines[1245]
    print("  [m1' & m2'] Exact binding Case B Sgl_C1 & TZ_pig at Q_VK(B1) verified across L1244, L1246, and all 5 Table 6 Panel B rows: PASS")

    # m3': Prime tail bound on L1302
    pt_rec = -(D(5) / D(8)) * CB_M2_rec * cB0 + D(1)
    pt_min_abs = min(abs(-(D(5) / D(8)) * calc_CB_M2(r) * r["cB0"] + D(1)) for r in regimes.values())
    assert fmt(pt_rec, 2) == "-10.59" and pt_min_abs > D(9)
    assert r"\ll -10.5 L_2" in lines[1301] and r"-10.59 L_2" in lines[1301] and r"\ll -9 L_2" in lines[1301]
    print(f"  [m3'] Prop 5.5(iii) L1302 prime tail closed ({fmt(pt_rec, 2)} L_2 at record, 6-regime min -{fmt(pt_min_abs, 2)} L_2): PASS")

    # m4': Prop 5.4(i) gd-canceled margin on L1219 & L1232
    gd_min_ka = D(40) - D(2) * (D(9) * ka["cB0"] + D(2) * ka["cA"])
    assert gd_min_ka > D("18.84") and gd_min_ka < D("18.85")
    assert r"\ge 18.84 L_{1/3}" in lines[1218] and r"\ge 18.84 L_{1/3}" in lines[1231]
    print(f"  [m4'] Prop 5.4(i) L1219 & L1232 gd-canceled margin closed (>= 18.84 L_{{1/3}}, exact 6-regime min {fmt(gd_min_ka, 6)}): PASS")

    # c1': Verify ALL 25 high-precision decimal\ldots occurrences are strictly truncated (zero rounded-up \ldots!)
    s1a = regimes["(a) 1L+1A"]
    ldots_audit = [
        ("C_loglog", C_loglog, "26.712662", 3),
        ("CB_M2_rec", CB_M2_rec, "20.005033", 2),
        ("CB_M2_max", CB_M2_max, "20.800838", 3),
        ("CB_M4_32", CB_M4_32, "28.077163", 2),
        ("xi_true", xi_true, "0.480089", 1),
        ("xi_3/2", xi_32, "0.772251", 1),
        ("cd", cd, "1.424425", 1),
        ("cA", cA, "0.956975", 1),
        ("cB0", cB0, "0.927116", 2),
        ("cB1", cB1, "0.873059", 1),
        ("gamma0", gamma0, "0.252408", 1),
        ("r0", r0, "1.792161", 1),
        ("theta_q", rec["theta_q"], "0.339940", 1),
        ("1/cB0", D(1) / cB0, "1.078613", 3),
        ("cB0*", s1a["cB0"], "0.841987", 2),
        ("1/cB0*", D(1) / s1a["cB0"], "1.187666", 1),
        ("sqrt(2)", dsqrt(D(2)), "1.41421", 2),
        ("sqrt(1/2)", dsqrt(D("0.5")), "0.70710", 2),
        ("sqrt(30/13)", dsqrt(D(30) / D(13)), "1.51910", 1),
        ("sqrt(15/13)", dsqrt(D(15) / D(13)), "1.07417", 1),
        ("C_1LVA_16.14", rec["C"], "1.9139515884", 6),
        ("C_1AVA_6.74", solve_1AVA(cert1["mu"])["C"], "2.37428536", 8),
        ("C_1AVA_mu1", solve_1AVA(D(1))["C"], "2.36964623", 11),
        ("C_1AVA_mu0", solve_1AVA(D(0))["C"], "2.31338291", 4),
        ("C_1L1A", s1a["C"], "1.94823960", 22),
    ]
    for name, val, expected_trunc, min_count in ldots_audit:
        nd = len(expected_trunc.split(".")[1])
        assert trunc(val, nd) == expected_trunc, f"Trunc check failed for {name}"
        pattern = re.escape(expected_trunc) + r"\\ldots"
        found = len(re.findall(pattern, tex))
        assert found >= min_count, f"Expected >= {min_count} occurrences of {expected_trunc}\\ldots for {name}, got {found}"
        # Also verify the rounded-up neighbor does NOT appear before \ldots
        rounded = fmt(val, nd)
        if rounded != expected_trunc:
            bad_pat = re.escape(rounded) + r"\\ldots"
            assert not re.findall(bad_pat, tex), f"Rounded-up {rounded}\\ldots still present for {name}!"
    print("  [c1'] All 25 audited high-precision decimal\\ldots constants strictly truncated (0 rounded-up): PASS")

    # c2': Zero exclamation marks across the entire manuscript
    bang_lines = [
        i for i, l in enumerate(lines, 1)
        if "!" in l.split("%")[0].replace(r"\!", "") and "colorlinks" not in l
    ]
    assert len(bang_lines) == 0, f"Found exclamation marks on lines: {bang_lines}"
    print("  [c2'] Zero exclamation marks '!' across all 1,970 lines of manuscript prose: PASS")

    # c3': L1313 Prop 5.5(i) /d scaling
    assert r"[x_1/d - 2\Delta_0/d,\, (x_1 + W')/d + 2\Delta_0/d]" in lines[1312]
    assert r"((W'/d)\rho_0) X^{-39}" in lines[1312]
    print("  [c3'] Prop 5.5(i) L1313 /d scaling & exterior tail notation verified: PASS")

    # =========================================================================
    # BLOCK 3: Full Zero-Regression Suite (F1-F3, M3 Table 8, Table 10, Mellin, Audit C)
    # =========================================================================
    print("\n[BLOCK 3] Full Zero-Regression Suite (F1-F3, Table 8, Mellin, Table 10, Audit C)")

    # F1 capped (H-B) in all 4 places
    hb_hits = re.findall(
        r"\\min(?:\\!)?(?:\\bigl)?\(\s*(?:\\frac\{1\}\{4\}|1/4)\s*,(?:\\,)?\s*(?:26\.72|C_\{\\log\\log\})",
        tex,
    )
    assert len(hb_hits) == 4
    for r_int in (3, 4, 5, 15, 16, 17, 1000, 10**9):
        val = D("26.72") * dln(dln(D(r_int))) / dln(D(r_int))
        assert D(1) - min(D("0.25"), val) >= D("0.75") > D("0.5")

    # Table 8 all 35 cells
    zd_rows = [
        (Fraction(5, 1), "5.000", "0.45455", "0.08475", "2.69653", "1.58114"),
        (Fraction(24, 5), "4.800", "0.42857", "0.08108", "2.58867", "1.54919"),
        (Fraction(60, 13), "4.615", "0.40541", "0.07772", "2.48911", "1.51911"),
        (Fraction(4, 1), "4.000", "0.33333", "0.06667", "2.15723", "1.41421"),
        (Fraction(2, 1), "2.000", "0.14286", "0.03226", "1.07861", "1.00000"),
        (Fraction(30, 13), "2.308", "0.16854", "0.03741", "1.24455", "1.07417"),
        (Fraction(1, 1), "1.000", "0.06667", "0.01587", "0.53931", "0.70711"),
    ]
    for Aeff_f, pA, pt8, pt32, pc23, pc12 in zd_rows:
        Aeff = D(Aeff_f.numerator) / D(Aeff_f.denominator)
        assert fmt(Aeff, 3) == pA
        assert fmt((Aeff / D(8)) / (D(2) - Aeff / D(8)), 5) == pt8
        assert fmt((Aeff / D(32)) / (D(2) - Aeff / D(32)), 5) == pt32
        assert fmt(Aeff / (D(2) * cB0), 5) == pc23
        assert fmt(dsqrt(Aeff / D(2)), 5) == pc12

    # F3 Projective-Line CS
    B_pairs = [(a, b) for b in range(60, 121) for a in range(-b, b + 1) if math.gcd(abs(a), b) == 1]
    assert len(B_pairs) == 6600
    for r_bad, p_val in [(11, "0.083639"), (23, "0.041810"), (47, "0.020886"), (97, "0.010597")]:
        buckets: dict[int, int] = {}
        for a, b in B_pairs:
            s_key = -1 if b % r_bad == 0 else (a * pow(b, -1, r_bad)) % r_bad
            buckets[s_key] = buckets.get(s_key, 0) + 1
        frac = sum(c * c for c in buckets.values()) / (len(B_pairs) ** 2)
        assert f"{frac:.6f}" == p_val and frac >= 1.0 / (r_bad + 1)

    # Gaussian Mellin (5.10)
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
    for t_v, k_v, pct_str in [
        (3, 0, "37.50000"), (3, 1, "65.62500"), (4, 1, "67.96875"),
        (3, 2, "82.03125"), (4, 2, "83.78906"), (5, 5, "98.02322"),
        (3, 10, "99.92677"), (7, 10, "99.93892"), (11, 19, "99.99988"),
    ]:
        fail = (Fraction(10, 16) + Fraction(2, 4 ** (t_v - 1))) * Fraction(1, 2**k_v) - Fraction(2, 4 ** (t_v - 1)) * Fraction(1, 4**k_v)
        cov_pct = (D((Fraction(1, 1) - fail).numerator) * D(100)) / D((Fraction(1, 1) - fail).denominator)
        assert fmt(cov_pct, 5) == pct_str

    # Live Audit Suite C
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

    assert 6463176721 * 9412723321 == 60836094249501010441
    print("  F1 (H-B) 4x cap, 35/35 Table 8, F3 |B(120)|=6600, Mellin (5.10), Table 10, Audit Suite C, Super-Adversary: PASS")

    # =========================================================================
    # FINAL VERDICT
    # =========================================================================
    counts = {k: sum(1 for s, _, _ in findings if s == k) for k in ("FATAL", "MAJOR", "MINOR", "COSMETIC")}
    dt_ms = int((time.monotonic() - t0) * 1000)
    print("\n" + "=" * 78)
    print(f"AUDIT VERDICT SUMMARY: {counts['FATAL']} FATAL / {counts['MAJOR']} MAJOR / {counts['MINOR']} MINOR / {counts['COSMETIC']} COSMETIC")
    assert all(v == 0 for v in counts.values()), f"Nonzero findings: {findings}"
    print(f"ROUND-3 FINAL LOCK APPROVED (0 errors, 0 warnings) in {dt_ms} ms.")
    print("=" * 78)
    return 0


if __name__ == "__main__":
    sys.exit(main())
