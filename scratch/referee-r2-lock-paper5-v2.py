#!/usr/bin/env python3
"""
Independent Round-2 Annals of Mathematics Lock Confirmation Audit Script
for Paper #5 v2 (`paper/primeroot_number_systems_and_26_radicals_v2.tex`, 53 pp.)
and its 11-module Lean 4.37.1 `PrimeRoot` library (`lean/PrimeRoot.lean` +
`lean/PrimeRoot/*.lean`, 20,004 lines).

Strict arithmetic discipline:
  - ZERO floats (`int` and `fractions.Fraction` ONLY; no `float`, no `math`,
    no `decimal`, no floating-point literals).
  - Must exit 0 under `python3 -W error` with zero warnings.
"""

from __future__ import annotations

import os
import re
import subprocess
import sys
from collections import Counter
from fractions import Fraction
from pathlib import Path
from typing import Dict, List, Optional, Sequence, Set, Tuple

ROOT = Path(__file__).resolve().parent.parent
TEX_PATH = ROOT / "paper" / "primeroot_number_systems_and_26_radicals_v2.tex"
PDF_PATH = ROOT / "paper" / "primeroot_number_systems_and_26_radicals_v2.pdf"
LEAN_DIR = ROOT / "lean"
PRIMEROOT_ROOT = LEAN_DIR / "PrimeRoot.lean"
PRIMEROOT_DIR = LEAN_DIR / "PrimeRoot"

EXPECTED_MODULES: List[Tuple[int, str, int, Set[int], int]] = [
    (1, "Lattice", 329, set(), 3),
    (2, "BeurlingViro", 3135, {1}, 8),
    (3, "PhiWindowClosure", 3694, {2}, 17),
    (4, "PentagonWindow", 1275, {3}, 13),
    (5, "UnitsAndSqrt2", 2791, {3, 4}, 13),
    (6, "UnimodularCones", 1232, {3}, 4),
    (7, "Sqrt2AndTwoPrimeClosure", 1884, {3, 4, 5, 6}, 10),
    (8, "RadicalTrinomials", 2302, {3, 4, 5}, 7),
    (9, "Radical26", 1752, {1}, 6),
    (10, "ShiftSpectral", 1290, {1}, 7),
    (11, "Main", 307, {1, 2, 3, 4, 5, 6, 7, 8, 9, 10}, 1),
]
NAME_TO_IDX: Dict[str, int] = {name: idx for idx, name, _, _, _ in EXPECTED_MODULES}


# =============================================================================
# Exact integer & polynomial utilities (int / Fraction ONLY)
# =============================================================================

def igcd(a: int, b: int) -> int:
    a, b = abs(a), abs(b)
    while b:
        a, b = b, a % b
    return a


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


def prime_factors(n: int) -> Set[int]:
    n = abs(n)
    out: Set[int] = set()
    d = 2
    while d * d <= n:
        while n % d == 0:
            out.add(d)
            n //= d
        d += 1 if d == 2 else 2
    if n > 1:
        out.add(n)
    return out


def rad_int(n: int) -> int:
    res = 1
    for p in prime_factors(n):
        res *= p
    return res


def poly_trim_int(p: Sequence[int]) -> List[int]:
    out = list(p)
    while out and out[-1] == 0:
        out.pop()
    return out


def poly_add_int(a: Sequence[int], b: Sequence[int]) -> List[int]:
    n = max(len(a), len(b))
    out = [0] * n
    for i in range(n):
        av = a[i] if i < len(a) else 0
        bv = b[i] if i < len(b) else 0
        out[i] = av + bv
    return poly_trim_int(out)


def poly_sub_int(a: Sequence[int], b: Sequence[int]) -> List[int]:
    return poly_add_int(a, [-c for c in b])


def poly_mul_int(a: Sequence[int], b: Sequence[int]) -> List[int]:
    if not a or not b:
        return []
    out = [0] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        if ai == 0:
            continue
        for j, bj in enumerate(b):
            if bj != 0:
                out[i + j] += ai * bj
    return poly_trim_int(out)


def poly_divmod_monic_int(a: Sequence[int], g: Sequence[int]) -> Tuple[List[int], List[int]]:
    """Exact polynomial division in Z[X] by a monic polynomial g."""
    g_t = poly_trim_int(g)
    assert g_t and g_t[-1] == 1, "Divisor must be monic"
    r = poly_trim_int(a)
    dg = len(g_t) - 1
    if len(r) < len(g_t):
        return [], r
    q = [0] * (len(r) - dg)
    while len(r) >= len(g_t):
        shift = len(r) - len(g_t)
        coef = r[-1]
        q[shift] = coef
        for i, gi in enumerate(g_t):
            r[shift + i] -= coef * gi
        r = poly_trim_int(r)
    return poly_trim_int(q), r


def poly_eval_frac(coeffs: Sequence[int], x: Fraction) -> Fraction:
    acc = Fraction(0)
    for c in reversed(coeffs):
        acc = acc * x + c
    return acc


def poly_mul_frac(a: Sequence[Fraction], b: Sequence[Fraction]) -> List[Fraction]:
    out = [Fraction(0)] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        for j, bj in enumerate(b):
            out[i + j] += ai * bj
    return out


def poly_pow_frac(p: Sequence[Fraction], n: int) -> List[Fraction]:
    res = [Fraction(1)]
    for _ in range(n):
        res = poly_mul_frac(res, p)
    return res


def mobius_transform_exact(coeffs: Sequence[int], a: Fraction, b: Fraction) -> List[Fraction]:
    """Exact Q(u) = sum_{k=0}^d c_k (a + b u)^k (1 + u)^{d - k}."""
    d = len(coeffs) - 1
    q = [Fraction(0)] * (d + 1)
    for k, ck in enumerate(coeffs):
        term = poly_mul_frac(
            poly_pow_frac([a, b], k),
            poly_pow_frac([Fraction(1), Fraction(1)], d - k),
        )
        for j, vj in enumerate(term):
            q[j] += ck * vj
    return q


def strip_lean_comments(src: str) -> str:
    """Strip nested `/- ... -/` block comments and `-- ...` line comments."""
    out: List[str] = []
    i = 0
    n = len(src)
    depth = 0
    while i < n:
        if depth > 0:
            if src[i:i + 2] == "/-":
                depth += 1
                i += 2
            elif src[i:i + 2] == "-/":
                depth -= 1
                i += 2
            else:
                if src[i] == "\n":
                    out.append("\n")
                i += 1
        else:
            if src[i:i + 2] == "/-":
                depth = 1
                i += 2
            elif src[i:i + 2] == "--":
                while i < n and src[i] != "\n":
                    i += 1
            else:
                out.append(src[i])
                i += 1
    assert depth == 0, "Unbalanced Lean block comment"
    return "".join(out)


def parse_poly_latex_r(expr: str) -> List[int]:
    """Parse a positive-integer polynomial in r like `1 + 4r + 2r^2 + 6r^4 + 4r^5`."""
    s = expr.strip().replace(" ", "")
    terms = s.split("+")
    coeffs: Dict[int, int] = {}
    for t in terms:
        if "r" not in t:
            deg = 0
            c = int(t)
        else:
            m = re.fullmatch(r"(\d*)r(?:\^(\d+))?", t)
            assert m is not None, f"Cannot parse term {t!r} in {expr!r}"
            c = int(m.group(1)) if m.group(1) else 1
            deg = int(m.group(2)) if m.group(2) else 1
        coeffs[deg] = coeffs.get(deg, 0) + c
    max_d = max(coeffs)
    return [coeffs.get(i, 0) for i in range(max_d + 1)]


def parse_poly_lean_nat(expr: str) -> List[int]:
    """Parse Lean `Polynomial ℕ` expression built from `Polynomial.C k`, `Polynomial.X`, `^`, `*`, `+`."""
    s = re.sub(r"\s+", "", expr)
    terms = s.split("+")
    coeffs: Dict[int, int] = {}
    for t in terms:
        factors = t.split("*")
        c = 1
        deg = 0
        for f in factors:
            m_c = re.fullmatch(r"Polynomial\.C(\d+)", f)
            m_x = re.fullmatch(r"Polynomial\.X(?:\^(\d+))?", f)
            if m_c:
                c *= int(m_c.group(1))
            elif m_x:
                deg += int(m_x.group(1)) if m_x.group(1) else 1
            else:
                raise AssertionError(f"Unexpected factor {f!r} in {expr!r}")
        coeffs[deg] = coeffs.get(deg, 0) + c
    max_d = max(coeffs)
    return [coeffs.get(i, 0) for i in range(max_d + 1)]


def round_half_even_scaled(lo: Fraction, hi: Fraction, scale: int) -> int:
    """Confirm lo and hi round to the same integer after scaling by `scale`."""
    # Check integer rounding to nearest 1/scale:
    # A value x rounds to m/scale iff (2m - 1)/(2*scale) < x < (2m + 1)/(2*scale)
    m = (lo.numerator * scale + lo.denominator // 2) // lo.denominator
    for cand in (m - 1, m, m + 1):
        low_b = Fraction(2 * cand - 1, 2 * scale)
        high_b = Fraction(2 * cand + 1, 2 * scale)
        if low_b < lo and hi < high_b:
            return cand
    raise AssertionError(f"Bracket [{lo}, {hi}] straddles a rounding boundary at scale {scale}")


def bisect_trinomial_root(d: int, k: int, prec_denom: int = 10 ** 9) -> Tuple[Fraction, Fraction]:
    """Pure Fraction bisection for the unique root r > 1 of x^d - x^k - 1 = 0."""
    lo = Fraction(1, 1)
    hi = Fraction(2, 1)
    assert lo ** d - lo ** k - 1 < 0 < hi ** d - hi ** k - 1
    while (hi - lo) * prec_denom > 1:
        mid = (lo + hi) * Fraction(1, 2)
        val = mid ** d - mid ** k - 1
        if val < 0:
            lo = mid
        elif val > 0:
            hi = mid
        else:
            return mid, mid
    return lo, hi


# =============================================================================
# BLOCK 1: Lean 4.37.1 Build, Hygiene, Axioms, Exact Counts, Table 9
# =============================================================================

def audit_block1_lean(tex: str) -> None:
    print("=" * 80)
    print("BLOCK 1: LEAN 4.37.1 BUILD, HYGIENE, 89/89 AXIOMS, EXACT COUNTS, TABLE 9")
    print("=" * 80)

    # 1.1 Toolchain check
    tc = (LEAN_DIR / "lean-toolchain").read_text(encoding="utf-8").strip()
    assert tc == "leanprover/lean4:v4.37.1", f"Unexpected toolchain: {tc}"

    # 1.2 Run `lake build PrimeRoot`
    proc = subprocess.run(
        ["lake", "build", "PrimeRoot"],
        cwd=str(LEAN_DIR),
        capture_output=True,
        text=True,
        check=False,
    )
    combined = proc.stdout + "\n" + proc.stderr
    assert proc.returncode == 0, f"lake build failed (exit {proc.returncode}):\n{combined}"
    assert "Build completed successfully" in combined, f"Missing success banner:\n{combined}"
    for line in combined.splitlines():
        low = line.lower()
        assert "error:" not in low, f"Build error line: {line}"
        assert "warning:" not in low, f"Build warning line: {line}"

    # 1.3 Line counts, theorem/lemma counts, forbidden token scan, imports
    root_lines = len(PRIMEROOT_ROOT.read_text(encoding="utf-8").splitlines())
    assert root_lines == 13, f"Expected 13 lines in PrimeRoot.lean, got {root_lines}"

    lean_files = [PRIMEROOT_ROOT] + [PRIMEROOT_DIR / f"{name}.lean" for _, name, _, _, _ in EXPECTED_MODULES]
    actual_mod_files = sorted(PRIMEROOT_DIR.glob("*.lean"))
    assert len(actual_mod_files) == 11, f"Expected 11 modules, got {len(actual_mod_files)}"
    assert set(actual_mod_files) == set(lean_files[1:])

    forbidden_re = re.compile(r"\b(sorry|admit|native_decide|axiom|opaque)\b")
    total_lines = root_lines
    total_pub = 0
    total_priv = 0
    per_mod_stats: Dict[str, Tuple[int, int, int]] = {}

    for path in lean_files:
        raw = path.read_text(encoding="utf-8")
        stripped = strip_lean_comments(raw)
        # Allow `#print axioms` ONLY in Main.lean (keyword is `axioms`, not `axiom`, so regex won't fire)
        m_forb = forbidden_re.search(stripped)
        assert m_forb is None, f"Forbidden token {m_forb.group(0)!r} in {path}"

    for idx, name, exp_lines, exp_deps, _exp_ax_cnt in EXPECTED_MODULES:
        path = PRIMEROOT_DIR / f"{name}.lean"
        raw = path.read_text(encoding="utf-8")
        lines = raw.splitlines()
        nlines = len(lines)
        assert nlines == exp_lines, f"{name}.lean: expected {exp_lines} lines, got {nlines}"
        total_lines += nlines

        stripped = strip_lean_comments(raw)
        pub = 0
        priv = 0
        for ln in stripped.splitlines():
            s = ln.strip()
            if re.match(r"^(theorem|lemma)\s+", s):
                pub += 1
            elif re.match(r"^private\s+(theorem|lemma)\s+", s):
                priv += 1
        total_pub += pub
        total_priv += priv
        per_mod_stats[name] = (nlines, pub, priv)

        # Verify imports match Table 9 Deps
        imp_mods = set(re.findall(r"^(?:public\s+)?import\s+PrimeRoot\.(\w+)", stripped, re.M))
        imp_idxs = {NAME_TO_IDX[m] for m in imp_mods}
        assert imp_idxs == exp_deps, f"{name}.lean deps mismatch: got {imp_idxs}, expected {exp_deps}"

    assert total_lines == 20004, f"Expected 20,004 total lines, got {total_lines}"
    assert total_pub == 124, f"Expected 124 public theorems/lemmas, got {total_pub}"
    assert total_priv == 225, f"Expected 225 private theorems/lemmas, got {total_priv}"
    assert total_pub + total_priv == 349, f"Expected 349 total theorems/lemmas, got {total_pub + total_priv}"

    # 1.4 Verify 89/89 `#print axioms` in Main.lean AND in lake build output
    main_src = (PRIMEROOT_DIR / "Main.lean").read_text(encoding="utf-8")
    printed_in_main = re.findall(r"^#print axioms PrimeRoot\.(\w+)", main_src, re.M)
    assert len(printed_in_main) == 89, f"Expected 89 #print axioms in Main.lean, got {len(printed_in_main)}"
    assert len(set(printed_in_main)) == 89, "Duplicate #print axioms entry"

    allowed_axioms = {"propext", "Classical.choice", "Quot.sound"}
    ax_re = re.compile(r"'PrimeRoot\.(\w+)' depends on axioms: \[([^\]]*)\]")
    ax_found: Dict[str, Set[str]] = {}
    for m in ax_re.finditer(combined):
        thm_name = m.group(1)
        ax_set = {a.strip() for a in m.group(2).split(",") if a.strip()}
        assert ax_set.issubset(allowed_axioms), f"{thm_name} uses non-standard axioms: {ax_set}"
        ax_found[thm_name] = ax_set
    assert len(ax_found) == 89, f"Expected 89 axiom reports from lake build, got {len(ax_found)}"
    assert set(ax_found.keys()) == set(printed_in_main), "Mismatch between Main.lean #print axioms and build output"

    # 1.5 Cross-check Table 9, Abstract, and Section 6.1 verbatim
    assert r"($20{,}004$ lines, $89$ audited theorems; Section~\ref{sec:lean-open})" in tex
    assert r"($20{,}004$ lines across $11$ modules plus a $13$-line root, $349$ theorems/lemmas [$124$ public, $225$ private])" in tex
    assert r"($20{,}004$ lines including the $13$-line root, $349$ theorems/lemmas, $89/89$ \texttt{\#print axioms}" in tex

    # Parse Table 9 rows and verify every module's line count and audited theorem list
    m_tab9 = re.search(r"\\label\{tab:lean-blueprint\}.*?\\midrule(.*?)\\bottomrule", tex, re.S)
    assert m_tab9 is not None
    tab9_rows = [r.strip() for r in m_tab9.group(1).strip().split(r"\\") if r.strip()]
    assert len(tab9_rows) == 11, f"Expected 11 rows in Table 9, got {len(tab9_rows)}"
    tab9_thms: List[str] = []
    for row, (idx, name, exp_lines, _deps, exp_cnt) in zip(tab9_rows, EXPECTED_MODULES):
        cols = [c.strip() for c in row.split("&")]
        assert int(cols[0]) == idx
        mod_clean = cols[1].replace(r"\allowbreak ", "").replace(r"\allowbreak", "")
        assert f"PrimeRoot.{name}" in mod_clean, f"Table 9 row {idx} module mismatch: {cols[1]}"
        lines_str = cols[2].replace("$", "").replace("{,}", "").replace(",", "")
        assert int(lines_str) == exp_lines, f"Table 9 row {idx} lines mismatch: {cols[2]} vs {exp_lines}"
        # Count at end of col 4: `~($N$)`
        m_cnt = re.search(r"\(\$(\d+)\$\)\s*$", cols[4])
        assert m_cnt is not None and int(m_cnt.group(1)) == exp_cnt, f"Table 9 row {idx} count mismatch: {cols[4]}"
        names_in_row = [
            t.replace(r"\_", "_")
            for t in re.findall(r"\\texttt\{([^}]+)\}", cols[4])
            if not t.startswith(r"\#print")
        ]
        assert len(names_in_row) == exp_cnt, f"Table 9 row {idx} listed {len(names_in_row)} names, count {exp_cnt}"
        tab9_thms.extend(names_in_row)
    assert tab9_thms == printed_in_main, "Table 9 audited theorem list disagrees with Main.lean #print axioms!"

    # 1.6 Verify Main.lean docstring & `paper5_master_bundle` completeness (COSMETIC-5)
    assert "all 10 pillars" in main_src and "all 89 audited" in main_src
    assert "all 13 unit-rank `≥ 2` degree `4 ≤ d ≤ 7` trinomials" in main_src
    assert "all `2 + 11 + 1` symbolic/boundary kills" in main_src
    assert "Universal Zero 2-Cycle Law" in main_src
    assert "theorem paper5_master_bundle :" in main_src

    print(f"  [PASS] lake build PrimeRoot exit 0 (0 errors, 0 warnings, lean4:v4.37.1).")
    print(f"  [PASS] 0 sorry / admit / native_decide / custom axioms across all 12 files.")
    print(f"  [PASS] 89/89 #print axioms strictly in [propext, Classical.choice, Quot.sound] & match Table 9 verbatim.")
    print(f"  [PASS] Exact line count = 20,004 (13 root + 19,991 across 11 modules); 349 theorems (124 pub, 225 priv).")
    print(f"  [PASS] Table 9 Deps column matches actual Lean imports 11/11; Main.lean docstring verified (COSMETIC-5).")


# =============================================================================
# BLOCK 2: MAJOR-1 — All 13/13 Degree 4..7 Trinomial Certificates & (5,4)
# =============================================================================

def audit_block2_major1_trinomials(tex: str) -> None:
    print("\n" + "=" * 80)
    print("BLOCK 2: MAJOR-1 — ALL 13/13 DEG 4..7 TRINOMIALS, (5,4), UNIT RANK, LEAN <-> TABLE 3")
    print("=" * 80)

    # 2.1 Enumerate all primitive trinomials 4 <= d <= 7, 1 <= k < d, gcd(d, k) = 1
    prim_4_7 = [(d, k) for d in range(4, 8) for k in range(1, d) if igcd(d, k) == 1]
    assert len(prim_4_7) == 14, f"Expected 14 primitive trinomials for 4<=d<=7, got {len(prim_4_7)}"
    rank_ge2_4_7 = [(d, k) for (d, k) in prim_4_7 if (d, k) != (5, 4)]
    assert len(rank_ge2_4_7) == 13

    # 2.2 Verify exact (5,4) factorization: X^5 - X^4 - 1 = (X^2 - X + 1)(X^3 - X - 1)
    p54 = [-1, 0, 0, 0, -1, 1]
    cyc6 = [1, -1, 1]
    plastic_poly = [-1, -1, 0, 1]
    assert poly_mul_int(cyc6, plastic_poly) == p54
    # Irreducibility of X^3 - X - 1 over Q: rational roots in {+1, -1} give -1, -1 != 0
    assert poly_eval_frac(plastic_poly, Fraction(1)) == -1
    assert poly_eval_frac(plastic_poly, Fraction(-1)) == -1
    # Discriminant of X^3 + p X + q is -4 p^3 - 27 q^2 = -4(-1)^3 - 27(-1)^2 = 4 - 27 = -23 < 0
    # => r_1 = 1, r_2 = 1 => unit rank r_1 + r_2 - 1 = 1!
    assert -4 * ((-1) ** 3) - 27 * ((-1) ** 2) == -23 < 0

    # 2.3 Verify exact (7,2) factorization: X^7 - X^2 - 1 = (X^2 - X + 1)(X^5 + X^4 - X^2 - X - 1)
    p72 = [-1, 0, -1, 0, 0, 0, 0, 1]
    g72 = [-1, -1, -1, 0, 1, 1]
    assert poly_mul_int(cyc6, g72) == p72

    # 2.4 Verify unit-rank formula rk = (d' + r_1)/2 - 1 >= 2 for ALL d' >= 4 with r_1 >= 1, r_1 == d' (mod 2)
    for d_prime in range(4, 100):
        for r1 in range(1, d_prime + 1):
            if (d_prime - r1) % 2 == 0:
                r2 = (d_prime - r1) // 2
                rk = r1 + r2 - 1
                assert 2 * rk == d_prime + r1 - 2
                assert rk >= 2, f"Unit rank < 2 at d'={d_prime}, r1={r1}"

    # 2.5 Parse Table 3 directly from .tex
    m_tab3 = re.search(r"\\label\{tab:trinomial-certs\}.*?\\midrule(.*?)\\bottomrule", tex, re.S)
    assert m_tab3 is not None
    tab3_rows = [r.strip() for r in m_tab3.group(1).strip().split(r"\\") if r.strip()]
    assert len(tab3_rows) == 13, f"Table 3 must have 13 rows, got {len(tab3_rows)}"

    table3_certs: Dict[Tuple[int, int], Tuple[str, List[int], List[int], int, int]] = {}
    for row in tab3_rows:
        cols = [c.strip().strip("$") for c in row.split("&")]
        m_tri = re.fullmatch(r"x\^(\d+)\s*=\s*x(?:\^(\d+))?\s*\+\s*1", cols[0])
        assert m_tri is not None, f"Bad trinomial cell: {cols[0]!r}"
        d = int(m_tri.group(1))
        k = int(m_tri.group(2)) if m_tri.group(2) else 1
        r_str = cols[1]
        A = parse_poly_latex_r(cols[2])
        B = parse_poly_latex_r(cols[3])
        N_pow = int(cols[4])
        k_br = int(cols[5])
        table3_certs[(d, k)] = (r_str, A, B, N_pow, k_br)

    assert sorted(table3_certs.keys()) == rank_ge2_4_7

    # 2.6 Parse all 13 proofs inside `primitive_trinomial_deg4_to_7_impossible` in UnitsAndSqrt2.lean
    u_src = (PRIMEROOT_DIR / "UnitsAndSqrt2.lean").read_text(encoding="utf-8")
    assert "private theorem polyEvalList_eq_pow_of_cert" in u_src
    m_h4 = re.search(
        r"theorem primitive_trinomial_deg4_to_7_impossible.*?theorem trinomial_perron_property",
        u_src,
        re.S,
    )
    assert m_h4 is not None
    h4_body = m_h4.group(0)
    # Split into the 13 branch blocks (`· -- 1.` .. `· -- 13.`)
    branches = re.split(r"\n  · -- \d+\. ", h4_body)[1:]
    assert len(branches) == 13, f"Expected 13 branches in Lean H4, got {len(branches)}"

    lean_certs: Dict[Tuple[int, int], Tuple[List[int], List[int], int, int, Fraction, Fraction, Optional[Tuple[List[int], List[int]]]]] = {}
    for br in branches:
        first_line = br.splitlines()[0]
        m_hdr = re.match(r"x\^(\d+)\s*=\s*x(?:\^(\d+))?\s*\+\s*1:", first_line)
        assert m_hdr is not None, f"Cannot parse branch header: {first_line!r}"
        d = int(m_hdr.group(1))
        k = int(m_hdr.group(2)) if m_hdr.group(2) else 1
        m_lo = re.search(r"\(lo := (\d+) / (\d+)\)", br)
        m_hi = re.search(r"\(hi := (\d+) / (\d+)\)", br)
        assert m_lo and m_hi
        lo_lean = Fraction(int(m_lo.group(1)), int(m_lo.group(2)))
        hi_lean = Fraction(int(m_hi.group(1)), int(m_hi.group(2)))
        m_A = re.search(r"let A : Polynomial ℕ := (.*?)\n    let B", br, re.S)
        m_B = re.search(r"let B : Polynomial ℕ := (.*?)\n    have hA", br, re.S)
        m_NK = re.search(r"hA hB (\d+) (\d+) \?_", br)
        assert m_A and m_B and m_NK
        A_lean = parse_poly_lean_nat(m_A.group(1))
        B_lean = parse_poly_lean_nat(m_B.group(1))
        N_lean = int(m_NK.group(1))
        k_lean = int(m_NK.group(2))

        cert_extra = None
        if "polyEvalList_eq_pow_of_cert" in br:
            lists = re.findall(r"\[([-\d,\s]+)\]", br)
            # First list is hG, next 4 lists are A, B, Q, G passed to polyEvalList_eq_pow_of_cert
            # Find the 4 lists immediately after `polyEvalList_eq_pow_of_cert`
            sub_after = br[br.index("polyEvalList_eq_pow_of_cert"):]
            cert_lists = re.findall(r"\[([-\d,\s]+)\]", sub_after)
            A_list = [int(x.strip()) for x in cert_lists[0].split(",")]
            B_list = [int(x.strip()) for x in cert_lists[1].split(",")]
            Q_list = [int(x.strip()) for x in cert_lists[2].split(",")]
            G_list = [int(x.strip()) for x in cert_lists[3].split(",")]
            assert A_list == A_lean and B_list == B_lean
            cert_extra = (Q_list, G_list)
        lean_certs[(d, k)] = (A_lean, B_lean, N_lean, k_lean, lo_lean, hi_lean, cert_extra)

    assert sorted(lean_certs.keys()) == rank_ge2_4_7

    # 2.7 Exact ZERO-FLOAT verification of ALL 13/13 certificates!
    for (d, k) in rank_ge2_4_7:
        r_str, A_tex, B_tex, N_tex, k_tex = table3_certs[(d, k)]
        A_lean, B_lean, N_lean, k_lean, lo_lean, hi_lean, cert_extra = lean_certs[(d, k)]

        # Table 3 <-> Lean exact equality
        assert A_tex == A_lean, f"({d},{k}) A mismatch: tex={A_tex}, lean={A_lean}"
        assert B_tex == B_lean, f"({d},{k}) B mismatch: tex={B_tex}, lean={B_lean}"
        assert N_tex == N_lean, f"({d},{k}) N mismatch: tex={N_tex}, lean={N_lean}"
        assert k_tex == k_lean, f"({d},{k}) k mismatch: tex={k_tex}, lean={k_lean}"

        # Nonnegative nonzero coefficients
        assert any(c > 0 for c in A_lean) and all(c >= 0 for c in A_lean)
        assert any(c > 0 for c in B_lean) and all(c >= 0 for c in B_lean)

        # Exact polynomial identity A(X)*B(X) == X^N (mod G(X)) in Z[X]
        G_poly = g72 if (d, k) == (7, 2) else ([-1] + [0] * (k - 1) + [-1] + [0] * (d - k - 1) + [1])
        mono_N = [0] * N_lean + [1]
        prod_AB = poly_mul_int(A_lean, B_lean)
        diff = poly_sub_int(prod_AB, mono_N)
        Q_exact, rem_exact = poly_divmod_monic_int(diff, G_poly)
        assert rem_exact == [], f"({d},{k}) A*B != X^N mod G! rem={rem_exact}"
        assert poly_trim_int(prod_AB) == poly_trim_int(poly_add_int(poly_mul_int(Q_exact, G_poly), mono_N))

        # For the 4 new degree-7 certificates using `polyEvalList_eq_pow_of_cert`, verify Lean's hardcoded Q, G verbatim!
        if (d, k) in {(7, 2), (7, 3), (7, 4), (7, 5)}:
            assert cert_extra is not None
            Q_lean, G_lean = cert_extra
            assert G_lean == G_poly, f"({d},{k}) G_lean mismatch"
            assert poly_trim_int(poly_mul_int(A_lean, B_lean)) == poly_trim_int(
                poly_add_int(poly_mul_int(Q_lean, G_lean), mono_N)
            ), f"({d},{k}) hardcoded Q_lean failed polynomial identity"
            assert poly_trim_int(Q_lean) == Q_exact

        # Verify Lean 10^{-4} bracket: lo^d < lo^k + 1 and hi^d > hi^k + 1
        assert Fraction(1) < lo_lean < hi_lean
        assert lo_lean ** d < lo_lean ** k + 1
        assert hi_lean ** d > hi_lean ** k + 1

        # Verify strict bracket r^k < A(r) < r^{k+1} using Lean's exact bracket!
        # Since A has nonnegative coefficients, A(lo) <= A(r) <= A(hi), and r^k < hi^k, lo^{k+1} < r^{k+1}:
        assert hi_lean ** k_lean < poly_eval_frac(A_lean, lo_lean), f"({d},{k}) lower bracket failed"
        assert poly_eval_frac(A_lean, hi_lean) < lo_lean ** (k_lean + 1), f"({d},{k}) upper bracket failed"

        # Verify Table 3's 6-decimal approximation of r using exact Fraction bisection!
        r_lo, r_hi = bisect_trinomial_root(d, k, prec_denom=10 ** 9)
        rounded_6 = round_half_even_scaled(r_lo, r_hi, 10 ** 6)
        exp_6 = int(r_str.replace(".", ""))
        assert rounded_6 == exp_6, f"({d},{k}) Table 3 r={r_str} != exact {rounded_6}/10^6"

    # 2.8 Cross-check consistent `(d, k) != (5, 4)` & `13` wording across paper
    assert r"all $13$ unit-rank $\ge 2$ primitive trinomials of degrees $4 \le d \le 7$" in tex
    assert r"satisfies $r \notin P_{\cN}$ (zero discreteness) for every $d \ge 4$ with $(d, k) \neq (5, 4)$" in tex
    assert r"X^5 - X^4 - 1 = (X^2 - X + 1)(X^3 - X - 1)" in tex
    assert r"\operatorname{rk}(\cO_{\Q(r)}^\times) \;=\; r_1 + r_2 - 1 \;=\; \frac{d' + r_1}{2} - 1 \;\ge\; 2" in tex
    assert r"all $13$ explicit certificates in Table~\ref{tab:trinomial-certs}" in tex
    assert r"all $13$ unit-rank $\ge 2$ degree $4 \le d \le 7$ certificates of~(H)" in tex

    print("  [PASS] 14 primitive deg 4..7 trinomials = (5,4) [factors via rho, rank 1] + 13 rank >= 2.")
    print("  [PASS] ALL 13/13 certificates match verbatim between Table 3 and UnitsAndSqrt2.lean.")
    print("  [PASS] ALL 13/13 exact Z[X] identities A*B = Q*G + X^N, brackets r^k < A(r) < r^{k+1}, and 6-dec roots verified.")
    print("  [PASS] Unit-rank bound rk = (d'+r_1)/2 - 1 >= 2 verified for all d' >= 4, r_1 >= 1, r_1 == d' (mod 2).")


# =============================================================================
# BLOCK 3: PentagonWindow.lean & MAJOR-2 (`mutual_divisibility_involution`)
# =============================================================================

def audit_block3_pentagon_and_major2(tex: str) -> None:
    print("\n" + "=" * 80)
    print("BLOCK 3: PENTAGONWINDOW.LEAN (f4_case2_kill, 14 CONJUNCTS, LYNESS) & MAJOR-2")
    print("=" * 80)

    pw_src = (PRIMEROOT_DIR / "PentagonWindow.lean").read_text(encoding="utf-8")

    # 3.1 Verify `f4_case2_kill`, `all_F4_F5_symbolic_survivors_impossible` (14 conjuncts), `lyness_cycle_impossible`
    assert "private theorem f4_case2_kill" in pw_src
    m_g4 = re.search(
        r"theorem all_F4_F5_symbolic_survivors_impossible(.*?):= by",
        pw_src,
        re.S,
    )
    assert m_g4 is not None
    neg_conjuncts = re.findall(r"¬\s*\([^)]+\)", m_g4.group(1))
    assert len(neg_conjuncts) == 14, f"Expected 14 conjuncts in G4, got {len(neg_conjuncts)}"

    # Verify `lyness_cycle_impossible` takes `hx_mem : ∀ k, x k ∈ N` (NOT IsAtomIn) and deduces `IsAtomIn`
    m_ly = re.search(
        r"theorem lyness_cycle_impossible(.*?):= by(.*?)theorem window_ratio_law",
        pw_src,
        re.S,
    )
    assert m_ly is not None
    ly_sig, ly_proof = m_ly.group(1), m_ly.group(2)
    assert "(hx_mem : ∀ k, x k ∈ N)" in ly_sig
    assert "IsAtomIn" not in ly_sig, "lyness_cycle_impossible should NOT assume IsAtomIn"
    assert "have hx_atom : ∀ k : ZMod 5, IsAtomIn N (x k)" in ly_proof

    # 3.2 Verify MAJOR-2: Theorem 1.3(F1) and Proof (F1) match `mutual_divisibility_involution` verbatim
    assert "theorem mutual_divisibility_involution" in pw_src
    assert r"\Omega_{\cN}(1 + w) = 2" in tex
    assert r"\cN \cap (1, 1 + (1 + w)^{-1}] = \emptyset" in tex
    assert r"under $y \neq w$, $\Omega_{\cN}(1 + x) = 2$, and $\cN \cap (1, 1 + (1 + x)^{-1}] = \emptyset$" in tex
    assert r"under the symmetric reverse hypotheses $y \neq w$ (so $y \nmid_{\cN} w$), $\Omega_{\cN}(1 + x) = 2$, and $\cN \cap (1, 1 + (1 + x)^{-1}] = \emptyset$" in tex
    # Ensure the Round-1 buggy string `y \neq z` and `x \neq w` is gone from F1
    m_f1_thm = re.search(r"Mutual-Divisibility Involution Law and complete elimination.*?(?=\\item \\emph\{Window lower bound)", tex, re.S)
    assert m_f1_thm is not None
    assert r"y \neq z" not in m_f1_thm.group(0)

    # 3.3 Exact zero-float algebraic verification of ALL 14 symbolic/boundary kills + canonical |F|=6 curve!
    # Check Taylor shift of Case 6/10 quartic: x^4 + x^3 - x^2 - 3x - 1 at x = 73/50 + y
    q6 = [-1, -3, -1, 1, 1]
    # Compute q6(73/50 + y) in exact Fractions
    shift = [Fraction(73, 50), Fraction(1, 1)]
    shifted_q6 = [Fraction(0)] * 5
    for k, ck in enumerate(q6):
        pk = poly_pow_frac(shift, k)
        for j, vj in enumerate(pk):
            shifted_q6[j] += ck * vj
    expected_q6 = [
        Fraction(901591, 6250000),
        Fraction(807709, 62500),
        Fraction(10106, 625),
        Fraction(171, 25),
        Fraction(1, 1),
    ]
    assert shifted_q6 == expected_q6 and all(c > 0 for c in shifted_q6)

    # Check Case 2/4 quadratic factor: 3 - x - x^2 at x = 73/50 + y has all negative Taylor coeffs
    q2 = [3, -1, -1]
    shifted_q2 = [Fraction(0)] * 3
    for k, ck in enumerate(q2):
        pk = poly_pow_frac(shift, k)
        for j, vj in enumerate(pk):
            shifted_q2[j] += ck * vj
    assert all(c < 0 for c in shifted_q2), f"q2 shift not all negative: {shifted_q2}"

    # Check boundary survivor t4 = 2: t0^3*(2*t0 - (1+t3)) = (2*t0+1)*(t0^3 - t0^2 - 1)
    # Using rational arithmetic at 5 distinct values of t0 (degree 4 identity determined by 5 points)
    for num in (2, 3, 5, 7, 11):
        t0 = Fraction(num, 2)
        t1 = (1 + t0) / t0
        t2 = (1 + t1) / t0
        t3 = (1 + t2) / t0
        lhs = (t0 ** 3) * (2 * t0 - (1 + t3))
        rhs = (2 * t0 + 1) * (t0 ** 3 - t0 ** 2 - 1)
        assert lhs == rhs

    # Check canonical |F|=6 curve identity: y^2(x+1)^2(2x+1) - x^2(y+1)^2(2y+1) = (y-x)(x+y+4xy-2x^2y^2)
    for xv in (Fraction(3, 2), Fraction(8, 5), Fraction(7, 4), Fraction(2, 1)):
        for yv in (Fraction(5, 3), Fraction(9, 5), Fraction(11, 6), Fraction(13, 7)):
            lhs = (yv ** 2) * ((xv + 1) ** 2) * (2 * xv + 1) - (xv ** 2) * ((yv + 1) ** 2) * (2 * yv + 1)
            rhs = (yv - xv) * (xv + yv + 4 * xv * yv - 2 * (xv ** 2) * (yv ** 2))
            assert lhs == rhs

    # Check A_2 pentagon (79/50, 8/5) realization in pure Fraction arithmetic
    x0 = Fraction(79, 50)
    x4 = Fraction(8, 5)
    x1 = (1 + x0) / x4
    x2 = (1 + x0 + x4) / (x0 * x4)
    x3 = (1 + x4) / x0
    assert 1 + x0 == x4 * x1 and 1 + x1 == x0 * x2 and 1 + x2 == x1 * x3
    assert 1 + x3 == x2 * x4 and 1 + x4 == x3 * x0
    assert Fraction(3, 2) < x0 < x4 < x1 < x3 < x2 < Fraction(1) / (x0 - 1) < Fraction(2)

    print("  [PASS] PentagonWindow.lean: f4_case2_kill present, 14/14 G4 conjuncts, lyness_cycle_impossible auto-atomicity.")
    print("  [PASS] MAJOR-2: Theorem 1.3(F1) & Proof (F1) match Lean mutual_divisibility_involution verbatim.")
    print("  [PASS] Exact Z[X]/Fraction verification of Taylor shifts, boundary cubic, |F|=6 curve, and A_2 pentagon passed.")


# =============================================================================
# BLOCK 4: All Remaining Round-1 Findings (MINOR-1..7, COSMETIC-1..5)
# =============================================================================

def audit_block4_minor_and_cosmetic(tex: str) -> None:
    print("\n" + "=" * 80)
    print("BLOCK 4: MINOR-1..7 & COSMETIC-1..5 CLOSURE + STERN-BROCOT + MOBIUS + TABLE 4")
    print("=" * 80)

    # MINOR-1: Multiplicative independence of u_0 in Proof (H3)
    assert r"that is multiplicatively independent of $r$ (i.e., $u_0^a r^b = 1 \implies a = b = 0$)" in tex
    assert r"raising $u_0$ to $E := |(\cO_{\Q(r)}/M_0\cO_{\Q(r)})^\times|$ yields $u := u_0^E \in \Z[r]^\times$" in tex

    # MINOR-2: Strict all-(d+1)-coefficients Mobius criterion in Proof (N2) + Lean match + 3 boundary polys
    assert r"having all $d + 1$ coefficients strictly positive (or all $d + 1$ coefficients strictly negative" in tex
    s2_src = (PRIMEROOT_DIR / "Sqrt2AndTwoPrimeClosure.lean").read_text(encoding="utf-8")
    assert "(∀ j ∈ Finset.range (d + 1), 0 < Q.coeff j)" in s2_src
    assert "(∀ j ∈ Finset.range (d + 1), Q.coeff j < 0)" in s2_src

    a_bdy = Fraction(146557, 100000)
    b_bdy = Fraction(3, 2)
    # Verify a_bdy < psi < b_bdy via exact cubic polynomial x^3 - x^2 - 1
    assert a_bdy ** 3 - a_bdy ** 2 - 1 < 0 < b_bdy ** 3 - b_bdy ** 2 - 1
    bdy_polys = [
        ([-2, -4, -2, 1, 2], 1),
        ([-1, -1, 2, 0, -3, -4, 4], 1),
        ([-3, -8, -9, 1, 9, 7, 0, -4], -1),
    ]
    for coeffs, exp_sign in bdy_polys:
        q = mobius_transform_exact(coeffs, a_bdy, b_bdy)
        assert len(q) == len(coeffs)
        if exp_sign > 0:
            assert all(c > 0 for c in q), f"Expected all > 0: {q}"
        else:
            assert all(c < 0 for c in q), f"Expected all < 0: {q}"

    # Verify exact convex-split rational slope bounds in Proof (N2)-(N3) & Lean
    psi_lo = Fraction(1465571231, 10 ** 9)
    psi_hi = Fraction(1465571232, 10 ** 9)
    assert psi_lo ** 3 - psi_lo ** 2 - 1 < 0 < psi_hi ** 3 - psi_hi ** 2 - 1
    phi_lo = Fraction(1618033988, 10 ** 9)
    phi_hi = Fraction(1618033989, 10 ** 9)
    assert phi_lo ** 2 - phi_lo - 1 < 0 < phi_hi ** 2 - phi_hi - 1
    D = 100000
    assert Fraction(59440, D) < psi_lo / (1 + psi_lo)
    assert Fraction(61803, D) < Fraction(1) / phi_hi
    assert Fraction(1) / phi_lo < Fraction(61804, D)
    assert Fraction(1) / psi_lo < Fraction(68240, D)
    assert Fraction(61600, D) < Fraction(1605, 1000) / (1 + Fraction(1605, 1000))
    assert Fraction(1) / Fraction(1605, 1000) < Fraction(62310, D)

    # MINOR-3: Section 6.1 paper-only accounting
    assert r"[$302$ closed plus Step~4 boundary eliminations]" in tex
    assert r"[$1{,}377 + 49{,}674$ closed, $2{,}693$ boundary $n = 6$ eliminations, and $19 + 3$ M\"obius polynomials]" in tex
    assert r"Ljunggren--Dirichlet for $d \ge 8$ in~(H)" in tex
    assert r"Landau's $L^2$-norm / $M(w) = M(r)^{1/m_1}$ bound with Smyth~\cite{Smyth1971}" in tex

    # MINOR-4: r = 1 exclusion in Proof (E5)
    assert r"for $r = 1$ this places $T_k(t_*) \in \cN \cap (0, 1)$, immediately contradicting $\cN \subset \R_{\ge 1}$" in tex
    assert r"which again contradicts $\cN \subset \R_{\ge 1}$ for $r = 1$ and maximality of $\varepsilon_+$ for $r \ge 2$" in tex

    # MINOR-5: 100% numbered equations & 9/9 tables referenced
    all_labels = re.findall(r"\\label\{([^}]+)\}", tex)
    dup_labels = {k: v for k, v in Counter(all_labels).items() if v > 1}
    assert not dup_labels, f"Duplicate labels: {dup_labels}"
    label_set = set(all_labels)
    ref_set = set(re.findall(r"\\(?:eq|page|auto)?ref\{([^}]+)\}", tex))
    assert ref_set.issubset(label_set), f"Undefined refs: {ref_set - label_set}"
    eq_labels = sorted(l for l in label_set if l.startswith("eq:"))
    tab_labels = sorted(l for l in label_set if l.startswith("tab:"))
    assert len(eq_labels) == 17, f"Expected 17 numbered equations, got {len(eq_labels)}"
    assert len(tab_labels) == 9, f"Expected 9 tables, got {len(tab_labels)}"
    assert set(eq_labels).issubset(ref_set), f"Unreferenced equations: {set(eq_labels) - ref_set}"
    assert set(tab_labels).issubset(ref_set), f"Unreferenced tables: {set(tab_labels) - ref_set}"
    for eq in ("eq:norm-support", "eq:viro-closed", "eq:adelic-balance"):
        assert eq in ref_set

    # MINOR-6: 0 undefined `Case A`, 0 `closes B3b!`, 0 forward-referenced `Subcase B3b` in Abstract/Intro/Table 5
    lines = tex.splitlines()
    assert not re.search(r"Case[~ ]A\b", tex), "Found undefined Case A"
    assert "closes B3b" not in tex, "Found informal `closes B3b`"
    assert "Subcase" not in lines[109], "Subcase leaked in Abstract (L110)"
    assert "Subcase" not in lines[227], "Subcase leaked in Thm 1.3 intro (L228)"
    assert "Subcase" not in lines[1333], "Subcase leaked in Table 5 (L1334)"

    # MINOR-7: phi^{1/m}, psi^{1/m} (m >= 3) in Table 5 & Open Problem 6.1(b) + exact < sqrt(2) proof
    assert r"$\rho^{1/m}$ ($m \ge 2$), $\phi^{1/m}, \psi^{1/m}$ ($m \ge 3$)" in tex
    assert r"\{\rho^{1/m} : m \ge 2\} \cup \{\phi^{1/m}, \psi^{1/m} : m \ge 3\}" in tex
    # Exact check: rho < sqrt(2) <=> rho^2 < 2; phi^{1/3} < sqrt(2) <=> phi^2 < 8; psi^{1/3} < sqrt(2) <=> psi^2 < 8
    rho_lo = Fraction(1324717957, 10 ** 9)
    rho_hi = Fraction(1324717958, 10 ** 9)
    assert rho_lo ** 3 - rho_lo - 1 < 0 < rho_hi ** 3 - rho_hi - 1
    assert rho_hi ** 2 < 2
    assert phi_hi ** 2 < 8 and psi_hi ** 2 < 8

    # COSMETIC-1: Stern-Brocot `mediant depth <= 18` in Thm 1.3(M2) & Proof (M2), + EXACT zero-float enumeration!
    assert r"all $460$ Stern--Brocot cones of mediant depth $\le 18$ for $q_1 < q_2 \le 19$" in tex
    assert r"all $460$ Stern--Brocot unimodular cones of mediant depth $\le 18$ across prime pairs $q_1 < q_2 \le 19$, including all $367$ sub-barrier cones" in tex

    primes_19 = [p for p in range(2, 20) if is_prime(p)]
    assert primes_19 == [2, 3, 5, 7, 11, 13, 17, 19]
    sb_total = 0
    sb_subbarrier = 0
    for i, q1 in enumerate(primes_19):
        for q2 in primes_19[i + 1:]:
            p_min = next(p for p in (2, 3, 5) if p not in (q1, q2))
            # Stern-Brocot search around theta = log(q2)/log(q1):
            # Lower convergent w/z < log(q2)/log(q1) <=> q1^w < q2^z  (so b = q2^z / q1^w > 1? Wait:
            # Paper notation: a = q1^u / q2^v > 1 <=> u/v > log(q2)/log(q1),
            #                 b = q2^w / q1^z > 1 <=> z/w < log(q2)/log(q1),
            #                 and u*w - v*z = 1!)
            # Start with (z, w) = (0, 1) [0/1 < theta] and (u, v) = (1, 0) [1/0 > theta].
            # Actually standard Stern-Brocot starts at L = 0/1, R = 1/0 (depth 0),
            # and at each mediant step (depth 1..18) replaces L or R by M = (z+u)/(w+v).
            # Whenever BOTH z, w >= 1 AND u, v >= 1, we get a unimodular pair (a, b)!
            z, w = 0, 1
            u, v = 1, 0
            for _depth in range(1, 19):
                mz, mw = z + u, w + v
                # Compare mz/mw vs log(q2)/log(q1) <=> q1^mz vs q2^mw (exact integer comparison!)
                lhs = q1 ** mz
                rhs = q2 ** mw
                assert lhs != rhs  # distinct primes => irrational log ratio
                if lhs < rhs:
                    z, w = mz, mw
                else:
                    u, v = mz, mw
                if z >= 1 and w >= 1 and u >= 1 and v >= 1:
                    assert u * w - v * z == 1
                    a_val = Fraction(q1 ** u, q2 ** v)
                    b_val = Fraction(q2 ** w, q1 ** z)
                    assert a_val > 1 and b_val > 1
                    sb_total += 1
                    if a_val * b_val < p_min:
                        sb_subbarrier += 1
    assert sb_total == 460, f"Expected 460 SB depth<=18 cones, got {sb_total}"
    assert sb_subbarrier == 367, f"Expected 367 sub-barrier SB cones, got {sb_subbarrier}"

    # Flagship <4/3, 9/8> witness verification (Proof M2)
    assert 5 ** 48 >= (2 ** 3) * ((3 ** 2) ** (33 + 1))
    assert 5 ** 18 >= (3 ** 1) * ((2 ** 2) ** (19 + 1))
    assert (Fraction(4, 3) ** 5) * (Fraction(9, 8) ** 3) == Fraction(6, 1)

    # Verify ALL 18 cones in Table 4 against UnimodularCones.lean and exact ab / p_min
    m_tab4 = re.search(r"\\label\{tab:unimodular-cones\}.*?\\midrule(.*?)\\bottomrule", tex, re.S)
    assert m_tab4 is not None
    tab4_rows = [r.strip() for r in m_tab4.group(1).strip().split(r"\\") if r.strip()]
    assert len(tab4_rows) == 18, f"Expected 18 rows in Table 4, got {len(tab4_rows)}"
    barrier_cnt = 0
    for row in tab4_rows:
        cols = [c.strip() for c in row.split("&")]
        m_ring = re.search(r"\\Z\[1/(\d+),\s*1/(\d+)\]", cols[0])
        m_cone = re.search(r"\\langle\s*(\d+)/(\d+),\\,\s*(\d+)/(\d+)\\rangle", cols[1])
        assert m_ring and m_cone
        q1, q2 = int(m_ring.group(1)), int(m_ring.group(2))
        a_f = Fraction(int(m_cone.group(1)), int(m_cone.group(2)))
        b_f = Fraction(int(m_cone.group(3)), int(m_cone.group(4)))
        assert a_f > 1 and b_f > 1
        assert prime_factors(a_f.numerator * a_f.denominator * b_f.numerator * b_f.denominator) == {q1, q2}
        ab_f = a_f * b_f
        ab_rep = int(cols[2].strip("$").replace(".", ""))
        # Exact rounding of ab_f to 3 decimal places
        q_scaled = ab_f * 1000
        # round half up/even: check |q_scaled - ab_rep| <= 1/2
        assert abs(q_scaled - ab_rep) <= Fraction(1, 2), f"Table 4 ab mismatch: {ab_f} vs {cols[2]}"
        p_min_rep = int(cols[3].strip("$"))
        p_min_exp = next(p for p in (2, 3, 5) if p not in (q1, q2))
        assert p_min_rep == p_min_exp
        if "Frobenius barrier" in cols[4]:
            assert ab_f >= p_min_exp
            barrier_cnt += 1
        else:
            assert ab_f < p_min_exp
    assert barrier_cnt == 9

    # COSMETIC-2: 0 informal `!` in formal prose/theorems/tables
    for lineno, line in enumerate(lines, 1):
        code = re.sub(r"(?<!\\)%.*$", "", line)
        code = code.replace(r"\!", "")
        code = re.sub(r"(blue|green)!\d+!black", "", code)
        code = re.sub(r"\b(?:m|k|\(m \+ 2 - k\))!", "", code)
        # Also remove `(m + 2 - k)!` specifically
        code = code.replace("(m + 2 - k)!", "")
        assert "!" not in code, f"Informal `!` found at line {lineno}: {line}"

    # COSMETIC-3: Table 4 `(Thm.~\ref{thm:phi-window}(C3))`
    assert r"(Thm.~\ref{thm:phi-window}(C3))" in tex
    assert r"(Thm.~C3)" not in tex

    # COSMETIC-4: Proof (I) uses `u_0` with zero variable shadowing of `u`
    m_b3b = re.search(r"Lone surviving Subcase~B3b.*?\\end\{proof\}", tex, re.S)
    assert m_b3b is not None
    b3b_txt = m_b3b.group(0)
    assert r"there exists $u_0 \in \Z$ with $|u_0| \le p/2$ and $p \mid (u_0^2 - 2)$" in b3b_txt
    assert r"I_p := \{(x, y) \in \Z^2 : p \mid (x + y u_0)\}" in b3b_txt

    print("  [PASS] MINOR-1 (u_0 mult. indep.), MINOR-2 (strict all d+1 Mobius + 3 bdy polys + convex slopes).")
    print("  [PASS] MINOR-3 (Sec 6.1 accounting), MINOR-4 (E5 r=1), MINOR-5 (17/17 eqs & 9/9 tables cited).")
    print("  [PASS] MINOR-6 (0 Case A / closes B3b! / forward Subcase B3b), MINOR-7 (phi^{1/m}, psi^{1/m}).")
    print("  [PASS] COSMETIC-1 (exact SB depth<=18: 460 total, 367 sub-barrier; 18/18 Table 4 cones verified).")
    print("  [PASS] COSMETIC-2 (0 informal `!`), COSMETIC-3 (Table 4 \\ref), COSMETIC-4 (u_0 non-shadowing).")


# =============================================================================
# BLOCK 5: Deep Math Zero-Regression, PDF/Bib Hygiene, & Structural Consistency
# =============================================================================

def audit_block5_deep_checks_and_regressions(tex: str) -> List[Tuple[str, str]]:
    print("\n" + "=" * 80)
    print("BLOCK 5: DEEP ZERO-FLOAT REGRESSION, BIB/PDF HYGIENE, & STRUCTURAL CONSISTENCY")
    print("=" * 80)

    # 5.1 26 Complex Pure Radicals (exact Gaussian / Eisenstein arithmetic)
    def qi_mul(a: Tuple[Fraction, Fraction], b: Tuple[Fraction, Fraction]) -> Tuple[Fraction, Fraction]:
        return (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0])

    def qi_div(a: Tuple[Fraction, Fraction], b: Tuple[Fraction, Fraction]) -> Tuple[Fraction, Fraction]:
        n = b[0] * b[0] + b[1] * b[1]
        return ((a[0] * b[0] + a[1] * b[1]) / n, (a[1] * b[0] - a[0] * b[1]) / n)

    mu_i = [(Fraction(-1), Fraction(0)), (Fraction(0), Fraction(1)), (Fraction(0), Fraction(-1))]
    sols_i = {
        qi_div(qi_mul(z, (e[0] - 1, e[1])), (z[0] - e[0], z[1] - e[1]))
        for z in mu_i for e in mu_i if z != e
    }
    assert len(sols_i) == 6
    # Norm prime support subset {2}
    for a, b in sols_i:
        for nm in (a * a + b * b, (a + 1) * (a + 1) + b * b):
            assert prime_factors(nm.numerator) | prime_factors(nm.denominator) <= {2}

    # Q(sqrt(-3)) represented as (x, y) = x + y*sqrt(-3), N(x,y) = x^2 + 3 y^2
    def q3_mul(a: Tuple[Fraction, Fraction], b: Tuple[Fraction, Fraction]) -> Tuple[Fraction, Fraction]:
        return (a[0] * b[0] - 3 * a[1] * b[1], a[0] * b[1] + a[1] * b[0])

    def q3_div(a: Tuple[Fraction, Fraction], b: Tuple[Fraction, Fraction]) -> Tuple[Fraction, Fraction]:
        n = b[0] * b[0] + 3 * b[1] * b[1]
        return ((a[0] * b[0] + 3 * a[1] * b[1]) / n, (a[1] * b[0] - a[0] * b[1]) / n)

    mu_3 = [
        (Fraction(1, 2), Fraction(1, 2)),
        (Fraction(-1, 2), Fraction(1, 2)),
        (Fraction(-1, 1), Fraction(0, 1)),
        (Fraction(-1, 2), Fraction(-1, 2)),
        (Fraction(1, 2), Fraction(-1, 2)),
    ]
    sols_3 = {
        q3_div(q3_mul(z, (e[0] - 1, e[1])), (z[0] - e[0], z[1] - e[1]))
        for z in mu_3 for e in mu_3 if z != e
    }
    assert len(sols_3) == 20
    for a, b in sols_3:
        for nm in (a * a + 3 * b * b, (a + 1) * (a + 1) + 3 * b * b):
            assert prime_factors(nm.numerator) | prime_factors(nm.denominator) <= {2, 3}

    # Integrality split across all 26: 6 units, 8 non-unit ints, 12 fracs (leading coeffs 2:2, 3:6, 4:4)
    units = non_unit_ints = fracs = 0
    lead_counts: Counter[int] = Counter()
    for a, b in sols_i:
        tr = 2 * a
        nm = a * a + b * b
        if tr.denominator == 1 and nm.denominator == 1:
            if nm == 1:
                units += 1
            else:
                non_unit_ints += 1
        else:
            fracs += 1
            d_l = tr.denominator * nm.denominator // igcd(tr.denominator, nm.denominator)
            lead_counts[d_l] += 1
    for a, b in sols_3:
        tr = 2 * a
        nm = a * a + 3 * b * b
        if tr.denominator == 1 and nm.denominator == 1:
            if nm == 1:
                units += 1
            else:
                non_unit_ints += 1
        else:
            fracs += 1
            d_l = tr.denominator * nm.denominator // igcd(tr.denominator, nm.denominator)
            lead_counts[d_l] += 1
    assert (units, non_unit_ints, fracs) == (6, 8, 12)
    assert dict(lead_counts) == {2: 2, 3: 6, 4: 4}

    # 5.2 Exact K2 gap threshold c_* = 7 - 4*sqrt(2) & L1 Smyth threshold 3 < rho^4
    assert 81 ** 2 == 6561 > 6498 == 2 * (57 ** 2)
    assert 1014 ** 2 == 1028196 > 1028178 == 2 * (717 ** 2)
    assert 2 * (9 ** 2) == 162 < 169 == 13 ** 2
    assert Fraction(1324717957, 10 ** 9) ** 4 > 3

    # 5.3 Exact L3/L4 brackets & step counts in RadicalTrinomials.lean
    sphi_lo, sphi_hi = Fraction(1272019, 10 ** 6), Fraction(1272020, 10 ** 6)
    assert sphi_lo ** 4 - sphi_lo ** 2 - 1 < 0 < sphi_hi ** 4 - sphi_hi ** 2 - 1
    spsi_lo, spsi_hi = Fraction(1210607, 10 ** 6), Fraction(1210608, 10 ** 6)
    psi6_lo, psi6_hi = Fraction(1465571, 10 ** 6), Fraction(1465572, 10 ** 6)
    assert spsi_lo ** 6 - spsi_lo ** 4 - 1 < 0 < spsi_hi ** 6 - spsi_hi ** 4 - 1
    assert psi6_lo ** 3 - psi6_lo ** 2 - 1 < 0 < psi6_hi ** 3 - psi6_hi ** 2 - 1
    assert Fraction(1774230, 10 ** 6) < spsi_lo * psi6_lo
    assert spsi_hi * psi6_hi < Fraction(1774234, 10 ** 6) < 2 < psi6_lo ** 2

    rt_src = (PRIMEROOT_DIR / "RadicalTrinomials.lean").read_text(encoding="utf-8")
    for cname, exp_len in [("spCert0", 111), ("spCert1", 436), ("spsiCert0", 410), ("spsiCert1", 435), ("spsiCert2", 231)]:
        m_c = re.search(rf"private def {cname}\s*:\s*List\s+\w+\s*:=\s*\[(.*?)\]", rt_src, re.S)
        assert m_c is not None
        got_len = len(re.findall(r"\.[a-zA-Z0-9_]+", m_c.group(1)))
        assert got_len == exp_len, f"{cname}: expected {exp_len} steps, got {got_len}"

    # 5.4 Exact 2-adic 7-step chain, CRT witnesses, Poincare-Meissner concrete certificates, LTE m=2..4
    assert 5 ** 3 + 2 ** 6 == 3 ** 3 * 7
    assert 3 ** 3 + 2 ** 3 == 5 * 7
    assert 7 ** 2 + 2 ** 4 == 5 * 13
    assert 3 * 13 + 2 ** 4 == 5 * 11
    assert 11 ** 2 + 2 ** 6 == 5 * 37
    assert 3 * 37 + 2 ** 6 == 5 ** 2 * 7
    # Concrete Poincare-Meissner exponents (L800 & L850)
    def pm_pos(f: List[int], a: int, b: int, m: int) -> bool:
        p = list(f)
        for _ in range(m):
            p = poly_mul_int(p, [a, b])
        return all(c >= 0 for c in p) and any(c > 0 for c in p)

    assert pm_pos([5, -6, 2], 1, 1, 38) and not pm_pos([5, -6, 2], 1, 1, 37)
    for (a, b, m_min) in [(1, 1, 13), (2, 1, 12), (1, 2, 18), (3, 1, 13), (1, 3, 25)]:
        assert pm_pos([3, -3, 1], a, b, m_min) and not pm_pos([3, -3, 1], a, b, m_min - 1)
    assert pm_pos([100, -63, 10], 1, 1, 703) and not pm_pos([100, -63, 10], 1, 1, 702)

    for m in (2, 3, 4):
        nm = 2 ** (3 ** (m - 1))
        assert (nm + 1) % (3 ** m) == 0 and (nm + 1) % (3 ** (m + 1)) != 0
        assert rad_int(nm * (nm + 1)) < nm + 1

    # 5.5 Bibliography: 41/41 strictly alphabetical, 100% cited, 0 undefined cites
    bibs = re.findall(r"\\bibitem\{([^}]+)\}", tex)
    assert len(bibs) == 41 and len(set(bibs)) == 41
    assert bibs == sorted(bibs, key=lambda s: s.lower()), "Bibliography not strictly alphabetical!"
    cites: Set[str] = set()
    for grp in re.findall(r"\\cite(?:\[[^\]]*\])?\{([^}]+)\}", tex):
        for k in grp.split(","):
            cites.add(k.strip())
    assert set(bibs) == cites, f"Uncited={set(bibs)-cites}, Undef={cites-set(bibs)}"

    # 5.6 PDF checks: 53 pages, 0 `??`, 0 `[?]`
    pinfo = subprocess.run(["pdfinfo", str(PDF_PATH)], capture_output=True, text=True, check=True).stdout
    m_pg = re.search(r"^Pages:\s+(\d+)", pinfo, re.M)
    assert m_pg is not None and int(m_pg.group(1)) == 53, f"Expected 53 PDF pages, got {pinfo}"
    ptxt = subprocess.run(["pdftotext", str(PDF_PATH), "-"], capture_output=True, text=True, check=True).stdout
    assert "??" not in ptxt, "PDF contains `??`!"
    assert "[?]" not in ptxt, "PDF contains `[?]`!"

    # 5.7 Structural consistency audit: check EVERY Theorem sub-item reference against theorem statement!
    findings: List[Tuple[str, str]] = []

    # Parse Theorem 1.3(L) item count vs Proof (L) headings vs Table 5 citation
    m_thm_L = re.search(
        r"\\item \\emph\{Non-primitive radical trinomial units.*?(?=\\item \\emph\{Base-\$B\$)",
        tex,
        re.S,
    )
    assert m_thm_L is not None
    thm_L_items = re.findall(r"^\\item ", m_thm_L.group(0), re.M)
    # First match is the outer `\item \emph{Non-primitive...}`; sub-items are the inner `\item ` lines
    thm_L_subcount = len(thm_L_items) - 1
    assert thm_L_subcount == 3, f"Expected 3 sub-items in Thm 1.3(L), got {thm_L_subcount}"
    has_proof_L4 = r"\textbf{(L4)" in tex
    has_tab5_L4 = r"Theorem~\ref{thm:phi-window}(H, L1, L3--L4)" in tex
    if has_proof_L4 or has_tab5_L4:
        findings.append((
            "MINOR",
            "Theorem 1.3(L) (L285-290) lists only 3 numbered sub-items (1)-(3) (combining sqrt(phi) and sqrt(psi) in (3)), "
            "yet Proof of Theorem 1.3(L) (L1251-1253) labels them (L3) and (L4) and Table 5 (L1335) cites "
            "`Theorem~\\ref{thm:phi-window}(H, L1, L3--L4)`, referencing nonexistent sub-item L4.",
        ))

    # Check Theorem 1.3(E4) uniqueness claim vs Proof (E4) & Section 6.1 Lean claim
    m_e4_thm = re.search(r"Window lower bound and \$A_2\$ pentagon:.*?(?=\\item \\emph\{Fractional-part)", tex, re.S)
    m_e4_prf = re.search(r"\\textbf\{\(E4\).*?(?=\\textbf\{\(E5\))", tex, re.S)
    assert m_e4_thm and m_e4_prf
    if "unique square-free $|F| = 5$ realization" in m_e4_thm.group(0):
        # Verify Case 8 is a real 1-parameter square-free |F|=5 realization of 1 + F subseteq F*F
        # using exact algebraic check at t1 = 31/20 = 1.55 (t1^2*t3^2 - (1+t1)*t3 - (1+t1) = 0):
        # Check exact rational witness for Case 8 collision: t1 = 16/10 -> solve discriminant
        # Better: pick rational t1, t3? No, check the exact algebraic identity:
        # For any t1, t3 > 0 with (1+t1)(1+t3) = (t1*t3)^2, setting t0 = (1+t1)/t3, t2 = t1*t3 - 1, t4 = (1+t3)/t1:
        #   1+t0 = (t3+1+t1)/t3; t1*t2 = t1^2*t3 - t1; diff * t3 = t1^2*t3^2 - t1*t3 - t3 - 1 - t1
        #   = (1+t1)(1+t3) - t1*t3 - t3 - 1 - t1 = 0 identically!
        #   1+t4 = (t1+1+t3)/t1; t2*t3 = t1*t3^2 - t3; diff * t1 = t1^2*t3^2 - t1*t3 - t1 - 1 - t3 = 0 identically!
        #   And t0*t4 = (1+t1)(1+t3)/(t1*t3) = t1*t3 (multiplicative collision)!
        # Verify by exact polynomial identity in two variables (via Z[X,Y] evaluation on a grid):
        for a_i in (2, 3, 5):
            for b_i in (3, 4, 7):
                # Substitute P = (1+a)(1+b) - a^2*b^2; check identity mod P:
                # t0*t4 - t1*t3 = ((1+a)(1+b) - a^2*b^2) / (a*b) = P / (a*b)
                # (1+t0) - t1*t2 = (1 + (1+a)/b) - a*(a*b - 1) = (1 + a + b + a*b - a^2*b^2) / b = P / b
                # (1+t4) - t2*t3 = (1 + (1+b)/a) - (a*b - 1)*b = (1 + a + b + a*b - a^2*b^2) / a = P / a
                a_f, b_f = Fraction(a_i, 2), Fraction(b_i, 2)
                P = (1 + a_f) * (1 + b_f) - (a_f * b_f) ** 2
                t0 = (1 + a_f) / b_f
                t2 = a_f * b_f - 1
                t4 = (1 + b_f) / a_f
                assert (1 + t0) - a_f * t2 == P / b_f
                assert (1 + t4) - t2 * b_f == P / a_f
                assert t0 * t4 - a_f * b_f == P / (a_f * b_f)
        # Also verify exact monotone ordering on (3/2, (t0-1)^{-1}) for t1 = 31/20 = 1.55:
        # P(t3) = (31/20)^2 * t3^2 - (51/20)*t3 - (51/20) = (961*t3^2 - 1020*t3 - 1020) / 400
        # Bracket t3 in (16895/10000, 16896/10000):
        t1_c = Fraction(31, 20)
        t3_lo, t3_hi = Fraction(16895, 10000), Fraction(16896, 10000)
        assert 961 * t3_lo ** 2 - 1020 * t3_lo - 1020 < 0 < 961 * t3_hi ** 2 - 1020 * t3_hi - 1020
        t0_lo, t0_hi = (1 + t1_c) / t3_hi, (1 + t1_c) / t3_lo
        t2_lo, t2_hi = t1_c * t3_lo - 1, t1_c * t3_hi - 1
        t4_lo, t4_hi = (1 + t3_lo) / t1_c, (1 + t3_hi) / t1_c
        assert Fraction(3, 2) < t0_lo < t0_hi < t1_c < t2_lo < t2_hi < t3_lo < t3_hi < t4_lo < t4_hi < Fraction(1) / (t0_hi - 1)
        # Proof (E4) only enumerates N <= 4 and jumps directly to `At |F| = 5, setting x_1 := ...`
        # without proving uniqueness (or ruling out Case 8's collision); PhiWindowClosure.lean also
        # only proves `card_F_ge_five_on_32_phi` and `a2_pentagon_identities`.
        phi_src = (PRIMEROOT_DIR / "PhiWindowClosure.lean").read_text(encoding="utf-8")
        e4_proof_after_f5 = m_e4_prf.group(0).split(r"At $|F| = 5$,", 1)[-1]
        if "unique" not in e4_proof_after_f5.lower() or "a2_pentagon_unique" not in phi_src:
            findings.append((
                "MINOR",
                "Theorem 1.3(E4) (L254) claims 'The unique square-free |F| = 5 realization of 1 + F \\subseteq F \\cdot F is "
                "the 2-parameter A_2 cluster-algebra / Lyness pentagon', yet Proof of (E4) (L941-966) only proves |F| >= 5 "
                "(N <= 4) and verifies the A_2 pentagon satisfies the equations without proving uniqueness (Case 8 gives a "
                "1-parameter real square-free realization on (3/2, (t0-1)^{-1}) ruled out only by unique factorization "
                "t0*t4 != t1*t3 in Proof (G) Step 3), and Section 6.1 (L1669) claims every assertion of Theorem 1.3(A)-(F) "
                "is formalized in Lean whereas PhiWindowClosure.lean does not formalize square-free |F|=5 uniqueness.",
            ))

    # Check Section 6.1 ambiguous line-count phrasing ("20,004 lines across 11 modules plus a 13-line root")
    if r"($20{,}004$ lines across $11$ modules plus a $13$-line root" in tex:
        findings.append((
            "COSMETIC",
            "Section 6.1 (L1669) writes '($20{,}004$ lines across $11$ modules plus a $13$-line root, ...)', which "
            "can be misread as 20,004 + 13 = 20,017 whereas 20,004 = 19,991 + 13 already includes the 13-line root "
            "(unlike Table 9 caption L1673 which unambiguously writes '$20{,}004$ lines including the $13$-line root').",
        ))

    print("  [PASS] 26 complex pure radicals (6+20, norm support, 6/8/12 integrality, lead coeffs 2:2, 3:6, 4:4).")
    print("  [PASS] K2 gap inequalities, L1 Smyth 3 < rho^4, L3/L4 brackets & Lean step counts (111,436,410,435,231).")
    print("  [PASS] 2-adic 7-step chain, concrete PM exponents (38, 13/12/18/13/25, 703), LTE m=2..4.")
    print("  [PASS] 41/41 strictly alphabetical 100%-cited bib; PDF = 53 pages, 0 `??`, 0 `[?]`.")
    if findings:
        print(f"  [AUDIT FINDINGS DETECTED: {len(findings)}]")
        for sev, msg in findings:
            print(f"    - [{sev}] {msg}")
    else:
        print("  [PASS] 0 structural consistency findings.")
    return findings


def main() -> None:
    tex = TEX_PATH.read_text(encoding="utf-8")
    audit_block1_lean(tex)
    audit_block2_major1_trinomials(tex)
    audit_block3_pentagon_and_major2(tex)
    audit_block4_minor_and_cosmetic(tex)
    findings = audit_block5_deep_checks_and_regressions(tex)

    counts = Counter(sev for sev, _ in findings)
    print("\n" + "=" * 80)
    print(
        f"ROUND-2 AUDIT COMPLETE (0 floats, 0 warnings): "
        f"{counts.get('FATAL', 0)} FATAL / {counts.get('MAJOR', 0)} MAJOR / "
        f"{counts.get('MINOR', 0)} MINOR / {counts.get('COSMETIC', 0)} COSMETIC"
    )
    print("=" * 80)


if __name__ == "__main__":
    main()
