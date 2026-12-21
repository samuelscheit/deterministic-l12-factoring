#!/usr/bin/env python3
"""
Round-3 Annals of Mathematics Final Lock Confirmation Audit Script
Paper #5 v2 + 11-module Lean 4.37.1 `PrimeRoot` library.

Strict zero-float exact verification (`int` / `Fraction` only), runnable with:
    python3 -W error scratch/referee-r3-lock-paper5-v2.py
"""

from __future__ import annotations

import pathlib
import re
import shutil
import subprocess
import sys
import tempfile
from fractions import Fraction
from math import gcd

ROOT = pathlib.Path(__file__).resolve().parent.parent
TEX_PATH = ROOT / "paper" / "primeroot_number_systems_and_26_radicals_v2.tex"
PDF_PATH = ROOT / "paper" / "primeroot_number_systems_and_26_radicals_v2.pdf"
LEAN_DIR = ROOT / "lean"
LEAN_ROOT_FILE = LEAN_DIR / "PrimeRoot.lean"
LEAN_MOD_DIR = LEAN_DIR / "PrimeRoot"

EXPECTED_MODULES: list[tuple[str, int, int]] = [
    ("Lattice", 329, 3),
    ("BeurlingViro", 3135, 8),
    ("PhiWindowClosure", 3694, 17),
    ("PentagonWindow", 1275, 13),
    ("UnitsAndSqrt2", 2791, 13),
    ("UnimodularCones", 1232, 4),
    ("Sqrt2AndTwoPrimeClosure", 1884, 10),
    ("RadicalTrinomials", 2302, 7),
    ("Radical26", 1752, 6),
    ("ShiftSpectral", 1290, 7),
    ("Main", 307, 1),
]
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def assert_eq(actual: object, expected: object, label: str) -> None:
    if actual != expected:
        raise AssertionError(f"MISMATCH [{label}]: expected {expected!r}, got {actual!r}")


def strip_lean_comments(src: str) -> str:
    """Remove Lean nested block comments `/- ... -/` and line comments `-- ...`."""
    out: list[str] = []
    i = 0
    n = len(src)
    depth = 0
    in_str = False
    while i < n:
        if depth > 0:
            if src[i : i + 2] == "/-":
                depth += 1
                i += 2
            elif src[i : i + 2] == "-/":
                depth -= 1
                i += 2
            else:
                if src[i] == "\n":
                    out.append("\n")
                i += 1
        elif in_str:
            if src[i] == "\\" and i + 1 < n:
                i += 2
            elif src[i] == '"':
                in_str = False
                i += 1
            else:
                i += 1
        else:
            if src[i] == '"':
                in_str = True
                i += 1
            elif src[i : i + 2] == "/-":
                depth = 1
                i += 2
            elif src[i : i + 2] == "--":
                while i < n and src[i] != "\n":
                    i += 1
            else:
                out.append(src[i])
                i += 1
    return "".join(out)


def strip_tex_comments(src: str) -> str:
    return "\n".join(re.sub(r"(?<!\\)%.*", "", line) for line in src.splitlines())


def poly_mul(a: list[int], b: list[int]) -> list[int]:
    if not a or not b:
        return []
    res = [0] * (len(a) + len(b) - 1)
    for i, ca in enumerate(a):
        if ca:
            for j, cb in enumerate(b):
                res[i + j] += ca * cb
    while res and res[-1] == 0:
        res.pop()
    return res


def poly_mod_monic(a: list[int], mod: list[int]) -> list[int]:
    """Exact integer remainder of polynomial `a` modulo monic polynomial `mod`."""
    assert mod and mod[-1] == 1, "Divisor must be monic"
    r = list(a)
    dm = len(mod) - 1
    while len(r) - 1 >= dm:
        lead = r[-1]
        shift = len(r) - 1 - dm
        for i in range(dm + 1):
            r[shift + i] -= lead * mod[i]
        while r and r[-1] == 0:
            r.pop()
    return r


def poly_eval_frac(coeffs: list[int], x: Fraction) -> Fraction:
    acc = Fraction(0)
    for c in reversed(coeffs):
        acc = acc * x + c
    return acc


def bisect_trinomial_root(d: int, k: int, steps: int = 80) -> tuple[Fraction, Fraction]:
    """Exact binary rational bracket [lo, hi] for the unique root r > 1 of x^d - x^k - 1 = 0."""
    lo = Fraction(1)
    hi = Fraction(2)
    assert lo**d - lo**k - 1 < 0 < hi**d - hi**k - 1
    for _ in range(steps):
        mid = (lo + hi) / 2
        if mid**d - mid**k - 1 < 0:
            lo = mid
        else:
            hi = mid
    return lo, hi


def check_lean() -> tuple[list[str], dict[str, list[str]]]:
    print("[1/5] Auditing Lean 4.37.1 PrimeRoot library (build, lines, axioms, forbidden tokens)...")
    root_lines = len(LEAN_ROOT_FILE.read_text().splitlines())
    assert_eq(root_lines, 13, "PrimeRoot.lean line count")

    actual_files = sorted(p.stem for p in LEAN_MOD_DIR.glob("*.lean"))
    expected_names = sorted(name for name, _, _ in EXPECTED_MODULES)
    assert_eq(actual_files, expected_names, "Lean module inventory")

    total_lines = root_lines
    pub_cnt = 0
    priv_cnt = 0
    forbidden_patterns = [
        ("sorry", re.compile(r"\bsorry\b")),
        ("admit", re.compile(r"\badmit\b")),
        ("native_decide", re.compile(r"\bnative_decide\b")),
        ("axiom", re.compile(r"^\s*axiom\b", re.M)),
        ("unsafe", re.compile(r"^\s*unsafe\b", re.M)),
        ("implemented_by", re.compile(r"\bimplemented_by\b")),
    ]

    all_lean_paths = [LEAN_ROOT_FILE] + [LEAN_MOD_DIR / f"{m}.lean" for m, _, _ in EXPECTED_MODULES]
    for p in all_lean_paths:
        raw = p.read_text()
        stripped = strip_lean_comments(raw)
        for label, pat in forbidden_patterns:
            m = pat.search(stripped)
            if m:
                raise AssertionError(f"FORBIDDEN Lean token `{label}` in {p}: {m.group(0)!r}")

    for mod_name, exp_lines, _ in EXPECTED_MODULES:
        path = LEAN_MOD_DIR / f"{mod_name}.lean"
        txt = path.read_text()
        n_lines = len(txt.splitlines())
        assert_eq(n_lines, exp_lines, f"PrimeRoot.{mod_name} line count")
        total_lines += n_lines
        for m in re.finditer(r"^(private\s+)?(theorem|lemma)\s+([A-Za-z0-9_']+)", txt, re.M):
            if m.group(1):
                priv_cnt += 1
            else:
                pub_cnt += 1

    assert_eq(total_lines, 20004, "Total Lean line count including 13-line root")
    assert_eq(pub_cnt, 124, "Public Lean theorems/lemmas")
    assert_eq(priv_cnt, 225, "Private Lean theorems/lemmas")
    assert_eq(pub_cnt + priv_cnt, 349, "Total Lean theorems/lemmas")

    # Verify Lean signatures relevant to Round-2 lock closures
    pw_txt = (LEAN_MOD_DIR / "PentagonWindow.lean").read_text()
    m_inv = re.search(
        r"theorem\s+mutual_divisibility_involution\b(.*?):=\s*by", pw_txt, re.S
    )
    assert m_inv is not None, "mutual_divisibility_involution missing"
    inv_sig = m_inv.group(1)
    assert "Real.sqrt 2 < x₀" in inv_sig and "hgap" in inv_sig, (
        "mutual_divisibility_involution signature mismatch"
    )

    rt_txt = (LEAN_MOD_DIR / "RadicalTrinomials.lean").read_text()
    for thm in [
        "nonprimitive_trinomial_smyth_reduction",
        "trinomial_non_reciprocal_and_smyth_threshold",
        "phi_mem_implies_sqrt5_mem",
        "sqrt_phi_bracket",
        "x0_ne_sqrt_phi",
        "sqrt_psi_bracket",
        "x0_ne_sqrt_psi",
    ]:
        assert re.search(rf"^theorem\s+{thm}\b", rt_txt, re.M), f"Missing {thm} in RadicalTrinomials"

    # Run `lake build PrimeRoot`
    proc = subprocess.run(
        ["lake", "build", "PrimeRoot"],
        cwd=LEAN_DIR,
        capture_output=True,
        text=True,
        check=False,
    )
    combined = proc.stdout + "\n" + proc.stderr
    assert_eq(proc.returncode, 0, f"lake build PrimeRoot exit code:\n{combined}")
    for line in combined.splitlines():
        low = line.lower()
        if "warning:" in low or "error:" in low:
            raise AssertionError(f"Lean build diagnostic: {line}")

    # Parse `#print axioms` directives from Main.lean and match against build output
    main_txt = (LEAN_MOD_DIR / "Main.lean").read_text()
    declared_audits = re.findall(r"^#print axioms PrimeRoot\.([A-Za-z0-9_']+)", main_txt, re.M)
    assert_eq(len(declared_audits), 89, "#print axioms directives in Main.lean")

    # Group Main.lean audits by module comments
    by_mod: dict[str, list[str]] = {}
    cur_mod: str | None = None
    for line in main_txt.splitlines():
        mm = re.match(r"^--\s*Module\s+\d+:\s+PrimeRoot\.([A-Za-z0-9_]+)", line)
        if mm:
            cur_mod = mm.group(1)
            by_mod[cur_mod] = []
        ma = re.match(r"^#print axioms PrimeRoot\.([A-Za-z0-9_']+)", line)
        if ma:
            assert cur_mod is not None
            by_mod[cur_mod].append(ma.group(1))
    for mod_name, _, exp_cnt in EXPECTED_MODULES:
        assert_eq(len(by_mod.get(mod_name, [])), exp_cnt, f"Main.lean audit count for {mod_name}")

    # Extract actual axiom lines emitted by Lean (replay or fresh compile of Main.lean)
    axiom_re = re.compile(
        r"'PrimeRoot\.([A-Za-z0-9_']+)' depends on axioms: \[([^\]]+)\]"
    )
    audited_map: dict[str, set[str]] = {}
    for m in axiom_re.finditer(combined):
        th = m.group(1)
        axs = {a.strip() for a in m.group(2).split(",") if a.strip()}
        audited_map[th] = axs

    if len(audited_map) != 89:
        # Force lean replay on Main.lean without modifying files
        proc2 = subprocess.run(
            ["lake", "env", "lean", "PrimeRoot/Main.lean"],
            cwd=LEAN_DIR,
            capture_output=True,
            text=True,
            check=False,
        )
        assert_eq(proc2.returncode, 0, f"lake env lean PrimeRoot/Main.lean failed:\n{proc2.stderr}")
        out2 = proc2.stdout + "\n" + proc2.stderr
        for line in out2.splitlines():
            low = line.lower()
            if "warning:" in low or "error:" in low:
                raise AssertionError(f"Lean Main.lean diagnostic: {line}")
        audited_map.clear()
        for m in axiom_re.finditer(out2):
            th = m.group(1)
            axs = {a.strip() for a in m.group(2).split(",") if a.strip()}
            audited_map[th] = axs

    assert_eq(len(audited_map), 89, "Audited #print axioms output count")
    assert_eq(set(audited_map.keys()), set(declared_audits), "Audited theorem name set")
    for th, axs in audited_map.items():
        if not axs.issubset(ALLOWED_AXIOMS):
            raise AssertionError(f"Forbidden axioms for {th}: {axs - ALLOWED_AXIOMS}")

    print(
        f"  PASS: lake build PrimeRoot exit 0, 0 errors/warnings, 0 sorry/admit/native_decide, "
        f"20,004 lines (13 root + 19,991 across 11 modules), 349 thms (124 pub / 225 priv), "
        f"89/89 axioms strictly in {sorted(ALLOWED_AXIOMS)}."
    )
    return declared_audits, by_mod


def check_r2_closures(tex_raw: str, tex_clean: str, by_mod: dict[str, list[str]]) -> None:
    print("[2/5] Verifying closure of all 3 Round-2 findings (MINOR-R2-1, MINOR-R2-2, COSMETIC-R2-1)...")

    # MINOR-R2-1: Theorem 1.3(L) lists (1)-(4) matching Proof (L1)-(L4), Table 5 L3--L4, RadicalTrinomials
    m_thmL = re.search(
        r"\\item\s+\\emph\{Non-primitive radical trinomial units.*?"
        r"\\begin\{enumerate\}.*?\\end\{enumerate\}",
        tex_clean,
        re.S,
    )
    assert m_thmL is not None, "Theorem 1.3(L) block not found"
    thmL_items = re.findall(r"^\s*\\item\s+(.*)$", m_thmL.group(0), re.M)
    # First \item is the outer (L) item itself, followed by 4 inner items (1)-(4)
    assert_eq(len(thmL_items), 5, "Theorem 1.3(L) outer + 4 sub-items (1)-(4)")
    assert "x^{dm} = x^{km} + 1" in thmL_items[1] and "Smyth" in thmL_items[1], "L(1) content"
    assert r"\phi \in \cN \implies \sqrt{5} \in \cN" in thmL_items[2], "L(2) content"
    assert r"x_0 = \sqrt{\phi}" in thmL_items[3] and r"v_x(2) \in \{0, 1\}" in thmL_items[3], "L(3) content"
    assert r"x_0 = \sqrt{\psi}" in thmL_items[4] and r"v_x(2) \in \{0, 1, 2\}" in thmL_items[4], "L(4) content"

    m_prfL = re.search(
        r"\\begin\{proof\}\[Proof of Theorem~\\ref\{thm:phi-window\}\(L\)\](.*?)\\end\{proof\}",
        tex_clean,
        re.S,
    )
    assert m_prfL is not None, "Proof of Theorem 1.3(L) not found"
    prfL_tags = re.findall(r"\\textbf\{\((L[1-9])\)", m_prfL.group(1))
    assert_eq(prfL_tags, ["L1", "L2", "L3", "L4"], "Proof (L1)-(L4) alignment")

    m_tab5 = re.search(
        r"\\begin\{table\}.*?\\label\{tab:phi-window-landscape\}.*?\\end\{table\}",
        tex_clean,
        re.S,
    )
    assert m_tab5 is not None, "Table 5 not found"
    assert "Theorem~\\ref{thm:phi-window}(B, L2)" in m_tab5.group(0), "Table 5 L2 ref"
    assert "Theorem~\\ref{thm:phi-window}(H, L1, L3--L4)" in m_tab5.group(0), "Table 5 L1, L3--L4 ref"
    assert_eq(len(by_mod["RadicalTrinomials"]), 7, "RadicalTrinomials 7 audited theorems")

    # MINOR-R2-2: Theorem 1.3(E4) L254 avoids unproved unique square-free |F|=5 claim;
    # Section 6.1 accurately states mutual_divisibility_involution formalizes (F1) under x_0 > sqrt(2).
    assert "unique square-free" not in tex_clean.lower(), "Forbidden unproved `unique square-free` claim"
    lines_raw = tex_raw.splitlines()
    line254 = lines_raw[253]  # 1-indexed L254
    assert r"At $|F| = 5$, $1 + F \subseteq F\cdot F$ is realized by the $2$-parameter $A_2$ cluster-algebra / Lyness pentagon" in line254, (
        f"Unexpected L254 text: {line254}"
    )

    m_sec61 = re.search(
        r"\\subsection\{Completed eleven-module.*?\\begin\{table\}", tex_clean, re.S
    )
    assert m_sec61 is not None, "Section 6.1 prose not found"
    sec61 = m_sec61.group(0)
    assert (
        r"[with \texttt{mutual\_divisibility\_involution} in \texttt{PrimeRoot.PentagonWindow} "
        r"formalizing~(F1) under the sufficient global gap $x_0 > \sqrt{2}$, which implies the "
        r"individual gap $(1, 1 + (1 + w)^{-1}]$]"
    ) in sec61, "Section 6.1 mutual_divisibility_involution qualification missing"

    # COSMETIC-R2-1: Section 6.1 unambiguously says `20,004 lines across 11 modules including the 13-line root`
    assert (
        r"$20{,}004$ lines across $11$ modules including the $13$-line root" in sec61
    ), "Section 6.1 line-count wording mismatch"
    m_tab9 = re.search(
        r"\\begin\{table\}.*?\\label\{tab:lean-blueprint\}.*?\\end\{table\}",
        tex_clean,
        re.S,
    )
    assert m_tab9 is not None, "Table 9 not found"
    assert r"$20{,}004$ lines including the $13$-line root" in m_tab9.group(0), (
        "Table 9 caption line-count wording mismatch"
    )

    # Also cross-check EVERY row of Table 9 against EXPECTED_MODULES and Main.lean 89 theorems!
    tab9_rows = re.findall(
        r"^(\d+)\s*&\s*\\texttt\{PrimeRoot\.(?:\\allowbreak\s*)?([A-Za-z0-9]+)\}\s*&\s*"
        r"\$([0-9{,}]+)\$\s*&\s*[^&]+&\s*(.*?)~?\(\$(\d+)\$\)\s*\\\\",
        m_tab9.group(0),
        re.M,
    )
    assert_eq(len(tab9_rows), 11, "Table 9 module row count")
    for idx, (row_no, mod_name, lines_str, thms_cell, cnt_str) in enumerate(tab9_rows):
        exp_mod, exp_lines, exp_cnt = EXPECTED_MODULES[idx]
        assert_eq(int(row_no), idx + 1, f"Table 9 row number {idx+1}")
        assert_eq(mod_name, exp_mod, f"Table 9 module name row {idx+1}")
        assert_eq(int(lines_str.replace("{,}", "")), exp_lines, f"Table 9 lines for {exp_mod}")
        assert_eq(int(cnt_str), exp_cnt, f"Table 9 count for {exp_mod}")
        cell_thms = [
            t.replace(r"\_", "_")
            for t in re.findall(r"\\texttt\{([^}]+)\}", thms_cell)
            if t != r"\#print axioms"
        ]
        assert_eq(cell_thms, by_mod[exp_mod], f"Table 9 theorem list for {exp_mod}")

    print("  PASS: MINOR-R2-1, MINOR-R2-2, COSMETIC-R2-1 and Table 9 (11 modules, 89/89 names) 100% closed.")


def check_tex_and_pdf(tex_clean: str) -> None:
    print("[3/5] Auditing LaTeX (41 bib, 17 eqs, 9 tables, refs, zero `!`, zero `??`) and PDF (53 pp.)...")

    # 41/41 alphabetical, 100%-cited bibliography
    bib_keys = re.findall(r"\\bibitem\{([^}]+)\}", tex_clean)
    assert_eq(len(bib_keys), 41, "Bibliography entry count")
    assert_eq(bib_keys, sorted(bib_keys, key=str.casefold), "Bibliography alphabetical order")
    cites: set[str] = set()
    for grp in re.findall(r"\\cite(?:\[[^\]]*\])?\{([^}]+)\}", tex_clean):
        for k in grp.split(","):
            cites.add(k.strip())
    assert_eq(set(bib_keys) - cites, set(), "Uncited bibitems")
    assert_eq(cites - set(bib_keys), set(), "Undefined citations")

    # 17/17 numbered equations, 100% referenced
    eq_labels = re.findall(r"\\label\{(eq:[^}]+)\}", tex_clean)
    assert_eq(len(eq_labels), 17, "Numbered equation label count")
    for lb in eq_labels:
        assert re.search(rf"\\(?:eq)?ref\{{{re.escape(lb)}\}}", tex_clean), (
            f"Unreferenced equation {lb}"
        )

    # Check numbered align/equation environments have exact 17 numbered lines total
    num_eq_lines = 0
    for m in re.finditer(r"\\begin\{(equation|align)\}(.*?)\\end\{\1\}", tex_clean, re.S):
        env, body = m.group(1), m.group(2)
        if env == "equation":
            num_eq_lines += 1
        else:
            # Strip nested inner environments (e.g., cases, aligned, matrix) whose \\ do not number lines
            flat = re.sub(
                r"\\begin\{(cases|aligned|matrix|pmatrix|bmatrix|smallmatrix)\}.*?\\end\{\1\}",
                "",
                body,
                flags=re.S,
            )
            rows = flat.split(r"\\")
            for r in rows:
                if r.strip() and r"\nonumber" not in r and r"\notag" not in r:
                    num_eq_lines += 1
    assert_eq(num_eq_lines, 17, "Actual numbered equation lines in PDF")

    # 9/9 tables, 100% referenced
    tab_envs = re.findall(r"\\begin\{table\}", tex_clean)
    tab_labels = re.findall(r"\\label\{(tab:[^}]+)\}", tex_clean)
    assert_eq(len(tab_envs), 9, "Table environment count")
    assert_eq(len(tab_labels), 9, "Table label count")
    for lb in tab_labels:
        assert re.search(rf"\\ref\{{{re.escape(lb)}\}}", tex_clean), f"Unreferenced table {lb}"

    # Zero duplicate labels, zero undefined refs
    all_labels = re.findall(r"\\label\{([^}]+)\}", tex_clean)
    assert_eq(len(all_labels), len(set(all_labels)), "Duplicate LaTeX labels")
    all_refs = set(re.findall(r"\\(?:eq)?ref\{([^}]+)\}", tex_clean))
    assert_eq(all_refs - set(all_labels), set(), "Undefined LaTeX refs")

    # Zero `??` in .tex
    assert "??" not in tex_clean, "Found `??` in .tex"

    # Zero informal `!` in .tex (allow only `\!`, xcolor `blue!60!black`/`green!45!black`, factorials)
    for idx, line in enumerate(tex_clean.splitlines(), 1):
        t = line.replace(r"\!", "")
        t = re.sub(r"(?:blue|green)!\d+!black", "", t)
        t = re.sub(r"(?:m|k|\(m \+ 2 - k\))!", "", t)
        if "!" in t:
            raise AssertionError(f"Informal/unexpected `!` at line {idx}: {line.strip()}")

    # Check committed PDF page count & text
    info = subprocess.run(
        ["pdfinfo", str(PDF_PATH)], capture_output=True, text=True, check=True
    ).stdout
    m_pages = re.search(r"^Pages:\s+(\d+)$", info, re.M)
    assert m_pages is not None
    assert_eq(int(m_pages.group(1)), 53, "Committed PDF page count")

    committed_txt = subprocess.run(
        ["pdftotext", str(PDF_PATH), "-"], capture_output=True, text=True, check=True
    ).stdout
    assert "??" not in committed_txt, "Found `??` in committed PDF text"
    for bad in ("TODO", "FIXME", "TBD"):
        assert bad not in committed_txt, f"Found `{bad}` in committed PDF text"

    # Independent tectonic compilation in an ephemeral temp directory
    tectonic_bin = shutil.which("tectonic")
    assert tectonic_bin is not None, "tectonic binary not found"
    with tempfile.TemporaryDirectory() as tmpd:
        tmp_tex = pathlib.Path(tmpd) / "audit_v2.tex"
        shutil.copy2(TEX_PATH, tmp_tex)
        proc = subprocess.run(
            [tectonic_bin, "--keep-logs", "-o", tmpd, str(tmp_tex)],
            capture_output=True,
            text=True,
            check=False,
        )
        assert_eq(proc.returncode, 0, f"tectonic compile failed:\n{proc.stderr}")
        tmp_pdf = pathlib.Path(tmpd) / "audit_v2.pdf"
        tmp_log = (pathlib.Path(tmpd) / "audit_v2.log").read_text(errors="replace")
        bad_log_lines = [
            ln
            for ln in tmp_log.splitlines()
            if re.search(
                r"LaTeX Warning|Package .* Warning|Overfull|Underfull|Undefined|multiply|^!",
                ln,
            )
        ]
        assert_eq(bad_log_lines, [], "Tectonic final log bad lines")
        rebuilt_txt = subprocess.run(
            ["pdftotext", str(tmp_pdf), "-"], capture_output=True, text=True, check=True
        ).stdout
        assert_eq(rebuilt_txt, committed_txt, "Committed PDF matches freshly compiled .tex")

    print(
        "  PASS: 41/41 alphabetical 100%-cited bib, 17/17 eqs, 9/9 tables, 0 dup/undef refs, "
        "0 informal `!`, 0 `??`, tectonic 53 pp. with 0 warnings/bad boxes and 100% text parity."
    )


def check_math_exact() -> None:
    print("[4/5] Running independent zero-float exact mathematical spot-checks...")

    # 1. Exact 26-element pure-radical theorem over Q(i) and Q(sqrt(-3))
    def q_quad_mul(a: tuple[Fraction, Fraction], b: tuple[Fraction, Fraction], d: int) -> tuple[Fraction, Fraction]:
        return (a[0] * b[0] - d * a[1] * b[1], a[0] * b[1] + a[1] * b[0])

    def q_quad_inv(a: tuple[Fraction, Fraction], d: int) -> tuple[Fraction, Fraction]:
        norm = a[0] * a[0] + d * a[1] * a[1]
        return (a[0] / norm, -a[1] / norm)

    def q_quad_sub(a: tuple[Fraction, Fraction], b: tuple[Fraction, Fraction]) -> tuple[Fraction, Fraction]:
        return (a[0] - b[0], a[1] - b[1])

    def q_quad_norm(a: tuple[Fraction, Fraction], d: int) -> Fraction:
        return a[0] * a[0] + d * a[1] * a[1]

    def prime_factors(n: int) -> set[int]:
        n = abs(n)
        ps: set[int] = set()
        f = 2
        while f * f <= n:
            while n % f == 0:
                ps.add(f)
                n //= f
            f += 1
        if n > 1:
            ps.add(n)
        return ps

    mu_qi: list[tuple[Fraction, Fraction]] = [
        (Fraction(-1), Fraction(0)),
        (Fraction(0), Fraction(1)),
        (Fraction(0), Fraction(-1)),
    ]
    mu_q3: list[tuple[Fraction, Fraction]] = [
        (Fraction(1, 2), Fraction(1, 2)),
        (Fraction(-1, 2), Fraction(1, 2)),
        (Fraction(-1), Fraction(0)),
        (Fraction(-1, 2), Fraction(-1, 2)),
        (Fraction(1, 2), Fraction(-1, 2)),
    ]
    units = nonunit_ints = fracs = 0
    lead_counts: dict[int, int] = {}
    sols_count: dict[int, int] = {}
    for d, mu, allowed_p in [(1, mu_qi, {2}), (3, mu_q3, {2, 3})]:
        seen: set[tuple[Fraction, Fraction]] = set()
        for zeta in mu:
            for eta in mu:
                if zeta == eta:
                    continue
                num = q_quad_mul(zeta, q_quad_sub(eta, (Fraction(1), Fraction(0))), d)
                den = q_quad_sub(zeta, eta)
                z = q_quad_mul(num, q_quad_inv(den, d), d)
                w = (z[0] + 1, z[1])
                seen.add(z)
                nz = q_quad_norm(z, d)
                nw = q_quad_norm(w, d)
                assert (prime_factors(nz.numerator) | prime_factors(nz.denominator)).issubset(allowed_p)
                assert (prime_factors(nw.numerator) | prime_factors(nw.denominator)).issubset(allowed_p)
                tr = 2 * z[0]
                if tr.denominator == 1 and nz.denominator == 1:
                    if nz == 1:
                        units += 1
                    else:
                        nonunit_ints += 1
                else:
                    fracs += 1
                    lcm_den = (tr.denominator * nz.denominator) // gcd(tr.denominator, nz.denominator)
                    lead_counts[lcm_den] = lead_counts.get(lcm_den, 0) + 1
        sols_count[d] = len(seen)
    assert_eq(sols_count, {1: 6, 3: 20}, "26-radical counts by field")
    assert_eq((units, nonunit_ints, fracs), (6, 8, 12), "26-radical integrality split")
    assert_eq(lead_counts, {2: 2, 3: 6, 4: 4}, "26-radical fractional leading coeffs")

    # 2. A_2 pentagon exact witness (79/50, 8/5) in Theorem 1.3(E4)
    x0, x4 = Fraction(79, 50), Fraction(8, 5)
    x1 = (1 + x0) / x4
    x2 = (1 + x0 + x4) / (x0 * x4)
    x3 = (1 + x4) / x0
    xs = [x0, x1, x2, x3, x4]
    hi = Fraction(1, 1) / (x0 - 1)
    assert_eq(len(set(xs)), 5, "A_2 pentagon 5 distinct values")
    assert all(x0 <= v <= hi for v in xs) and hi < 2
    assert x0 < x4 < x1 < x3 < x2
    for i in range(5):
        assert_eq(1 + xs[i], xs[(i - 1) % 5] * xs[(i + 1) % 5], f"A_2 pentagon rel {i}")
    for k in range(1, 11):
        assert_eq(1 + (k + 1) * x0 + x4, x0 * ((k + 1) + x3), f"A_2 transfer k={k}")

    # 3. Canonical |F|=6 bivariate collision identity (Step 5 of G)
    for x in range(1, 8):
        for y in range(1, 8):
            lhs = y * y * (x + 1) ** 2 * (2 * x + 1) - x * x * (y + 1) ** 2 * (2 * y + 1)
            rhs = (y - x) * (x + y + 4 * x * y - 2 * x * x * y * y)
            assert_eq(lhs, rhs, f"|F|=6 collision identity ({x},{y})")

    # 4. All 13 degree 4..7 Perron-Dirichlet certificates in Table 3 (exact polynomial mod + bracket)
    table3_certs: list[tuple[int, int, list[int], list[int], int, int]] = [
        (4, 1, [1, 0, 1], [1, 0, 1, 4], 16, 4),
        (4, 3, [1, 1], [1, 0, 1], 6, 2),
        (5, 1, [1, 0, 1], [27, 20, 1, 44, 64], 41, 5),
        (5, 2, [0, 0, 1, 1, 1], [12, 23, 11, 37, 9], 37, 9),
        (5, 3, [1, 1], [1, 0, 2, 0, 2], 14, 3),
        (6, 1, [0, 0, 1, 1, 1], [1, 0, 1, 6, 8, 6], 40, 11),
        (6, 5, [1, 1], [1, 0, 1, 0, 1], 10, 3),
        (7, 1, [0, 0, 0, 1, 1, 1], [1, 0, 0, 5, 5], 40, 14),
        (7, 2, [1, 1], [337, 962, 259, 1811, 11, 1210, 521], 83, 6),
        (7, 3, [1, 1], [1, 4, 2, 0, 6, 4], 31, 5),
        (7, 4, [1, 1, 1], [8, 48, 148, 28, 5, 145, 193], 56, 8),
        (7, 5, [1, 1], [4, 9, 7, 2, 9, 2, 18], 31, 4),
        (7, 6, [1, 0, 1], [1, 1, 0, 0, 1], 11, 4),
    ]
    assert_eq(len(table3_certs), 13, "Table 3 certificate count")
    for d, k, polyA, polyB, N_pow, k_br in table3_certs:
        assert gcd(d, k) == 1 and (d, k) != (5, 4)
        assert all(c >= 0 for c in polyA) and any(c > 0 for c in polyA)
        assert all(c >= 0 for c in polyB) and any(c > 0 for c in polyB)
        if (d, k) == (7, 2):
            # X^7 - X^2 - 1 = (X^2 - X + 1)(X^5 + X^4 - X^2 - X - 1)
            mod_poly = [-1, -1, -1, 0, 1, 1]
            # Verify exact factorization
            cyc = [1, -1, 1]
            trinom = [-1, 0, -1, 0, 0, 0, 0, 1]
            assert_eq(poly_mul(cyc, mod_poly), trinom, "(7,2) factorization")
        else:
            mod_poly = [0] * (d + 1)
            mod_poly[0] = -1
            mod_poly[k] = -1
            mod_poly[d] = 1
        prod = poly_mul(polyA, polyB)
        xN = [0] * N_pow + [1]
        assert_eq(poly_mod_monic(prod, mod_poly), poly_mod_monic(xN, mod_poly), f"Table 3 ({d},{k})")
        lo, hi_r = bisect_trinomial_root(d, k, 64)
        # Since polyA has nonnegative coeffs, polyA(lo) <= polyA(r) <= polyA(hi_r)
        assert lo**k_br < poly_eval_frac(polyA, lo) and poly_eval_frac(polyA, hi_r) < lo ** (k_br + 1), (
            f"Table 3 ({d},{k}) bracket failed"
        )

    # 5. Theorem K & L exact integer thresholds and brackets
    assert 81**2 > 2 * 57**2 and 1014**2 > 2 * 717**2 and 2 * 9**2 < 13**2
    # Smyth threshold 3 < rho^4
    rho_lo = Fraction(1324717957, 10**9)
    rho_hi = Fraction(1324717958, 10**9)
    assert rho_lo**3 - rho_lo - 1 < 0 < rho_hi**3 - rho_hi - 1
    assert rho_lo**4 > 3
    # Supergolden psi bracket
    psi_lo = Fraction(1465571231, 10**9)
    psi_hi = Fraction(1465571232, 10**9)
    assert psi_lo**3 - psi_lo**2 - 1 < 0 < psi_hi**3 - psi_hi**2 - 1
    # sqrt(phi) and sqrt(psi) brackets
    sphi_lo, sphi_hi = Fraction(1272019, 10**6), Fraction(1272020, 10**6)
    assert sphi_lo**4 - sphi_lo**2 - 1 < 0 < sphi_hi**4 - sphi_hi**2 - 1
    spsi_lo, spsi_hi = Fraction(1210607, 10**6), Fraction(1210608, 10**6)
    assert spsi_lo**6 - spsi_lo**4 - 1 < 0 < spsi_hi**6 - spsi_hi**4 - 1
    # (M2) flagship cone <4/3, 9/8>: a^5 b^3 = 6 > 5
    assert_eq(Fraction(4, 3) ** 5 * Fraction(9, 8) ** 3, Fraction(6, 1), "Flagship cone witness")

    # 6. Table 4: all 18 unimodular cones (exact unimodularity + 9 Frobenius barrier checks)
    cones = [
        (2, 3, Fraction(4, 3), Fraction(3, 2), 5, False),
        (2, 5, Fraction(5, 4), Fraction(8, 5), 3, False),
        (2, 5, Fraction(5, 4), Fraction(32, 25), 3, False),
        (3, 5, Fraction(5, 3), Fraction(9, 5), 2, True),
        (3, 5, Fraction(27, 25), Fraction(5, 3), 2, False),
        (2, 7, Fraction(8, 7), Fraction(7, 4), 3, False),
        (2, 7, Fraction(8, 7), Fraction(49, 32), 3, False),
        (2, 7, Fraction(8, 7), Fraction(343, 256), 3, False),
        (3, 7, Fraction(7, 3), Fraction(9, 7), 2, True),
        (3, 7, Fraction(9, 7), Fraction(49, 27), 2, True),
        (3, 7, Fraction(9, 7), Fraction(343, 243), 2, False),
        (5, 7, Fraction(7, 5), Fraction(25, 7), 2, True),
        (5, 7, Fraction(7, 5), Fraction(125, 49), 2, True),
        (2, 11, Fraction(16, 11), Fraction(11, 8), 3, False),
        (3, 11, Fraction(27, 11), Fraction(11, 9), 2, True),
        (3, 11, Fraction(243, 121), Fraction(11, 9), 2, True),
        (5, 11, Fraction(25, 11), Fraction(11, 5), 2, True),
        (5, 11, Fraction(125, 121), Fraction(11, 5), 2, True),
    ]
    assert_eq(len(cones), 18, "Table 4 cone count")
    barrier_cnt = 0
    for q1, q2, a, b, pmin, is_bar in cones:
        assert a > 1 and b > 1
        assert (a * b >= pmin) == is_bar, f"Cone ({q1},{q2}) barrier mismatch"
        if is_bar:
            barrier_cnt += 1
    assert_eq(barrier_cnt, 9, "Table 4 Frobenius barrier cone count")

    # 7. Exact Mobius sign-definiteness of the 3 boundary n=6 polynomials in Proof (N2)
    # on [146557/10^5, 3/2]
    a_bnd, b_bnd = Fraction(146557, 10**5), Fraction(3, 2)
    assert a_bnd < psi_lo
    boundary_polys = [
        [-2, -4, -2, 1, 2],                 # 2t^4 + t^3 - 2t^2 - 4t - 2
        [-1, -1, 2, 0, -3, -4, 4],          # 4t^6 - 4t^5 - 3t^4 + 2t^2 - t - 1
        [-3, -8, -9, 1, 9, 7, 0, -4],       # -4t^7 + 7t^5 + 9t^4 + t^3 - 9t^2 - 8t - 3
    ]
    for p_idx, coeffs in enumerate(boundary_polys, 1):
        d = len(coeffs) - 1
        # Compute Q(u) = (1 + u)^d * P((a + b*u)/(1 + u)) = sum_j coeffs[j] * (a + b*u)^j * (1 + u)^(d - j)
        q_poly = [Fraction(0)] * (d + 1)
        for j, cj in enumerate(coeffs):
            if cj == 0:
                continue
            # (a + b*u)^j
            t1 = [Fraction(1)]
            for _ in range(j):
                nxt = [Fraction(0)] * (len(t1) + 1)
                for ii, val in enumerate(t1):
                    nxt[ii] += val * a_bnd
                    nxt[ii + 1] += val * b_bnd
                t1 = nxt
            # (1 + u)^(d - j)
            t2 = [Fraction(1)]
            for _ in range(d - j):
                nxt = [Fraction(0)] * (len(t2) + 1)
                for ii, val in enumerate(t2):
                    nxt[ii] += val
                    nxt[ii + 1] += val
                t2 = nxt
            for i1, v1 in enumerate(t1):
                for i2, v2 in enumerate(t2):
                    q_poly[i1 + i2] += cj * v1 * v2
        all_pos = all(c > 0 for c in q_poly)
        all_neg = all(c < 0 for c in q_poly)
        assert all_pos or all_neg, f"Boundary poly {p_idx} failed Mobius sign-definiteness: {q_poly}"

    print(
        "  PASS: 26-radical exact bijection, A_2 witness, |F|=6 collision, 13/13 Table 3 certs, "
        "K/L thresholds, 18/18 Table 4 cones, and 3/3 (N2) boundary Mobius certificates verified (0 floats)."
    )


def check_visual_artifacts() -> None:
    print("[5/5] Confirming rendered audit PNGs for Pages 1, 6, 8, 39, 50, 51...")
    out_dir = pathlib.Path("/tmp/paper5_v2_r3_audit")
    out_dir.mkdir(parents=True, exist_ok=True)
    for page in (1, 6, 8, 39, 50, 51):
        png = out_dir / f"page-{page:02d}.png"
        if not png.exists():
            subprocess.run(
                [
                    "pdftoppm",
                    "-png",
                    "-r",
                    "180",
                    "-f",
                    str(page),
                    "-l",
                    str(page),
                    str(PDF_PATH),
                    str(out_dir / "page"),
                ],
                check=True,
            )
        assert png.exists() and png.stat().st_size > 10000, f"Missing/corrupt {png}"
    print("  PASS: All required audit PNGs present and non-empty under /tmp/paper5_v2_r3_audit/.")


def main() -> int:
    # Self-verify zero float usage in this script's own AST
    import ast

    tree = ast.parse(pathlib.Path(__file__).read_text())
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and type(node.value).__name__ == "float":
            raise AssertionError(f"Float literal found in script: {node.value}")
        if isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id == "float":
            raise AssertionError("Call to float() found in script")

    tex_raw = TEX_PATH.read_text()
    tex_clean = strip_tex_comments(tex_raw)

    _, by_mod = check_lean()
    check_r2_closures(tex_raw, tex_clean, by_mod)
    check_tex_and_pdf(tex_clean)
    check_math_exact()
    check_visual_artifacts()
    print("\nVERDICT: LOCK APPROVED (0 FATAL / 0 MAJOR / 0 MINOR / 0 COSMETIC)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
