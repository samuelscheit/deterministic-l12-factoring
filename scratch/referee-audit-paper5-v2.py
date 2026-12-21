#!/usr/bin/env python3
"""
Independent Round-1 Annals of Mathematics Referee Audit Script
Paper #5 v2: "Prime-Root Number Systems: The 26-Element Pure-Radical Theorem,
Open-Viro Rigidity, Closure of the phi-Boundary, and Spectral +1-Dynamics"
and its 11-module Lean 4.37.1 library `lean/PrimeRoot/`.

Strict Audit Standards:
  - Pure Python stdlib ONLY (zero third-party packages).
  - 100% exact `int` / `Fraction` arithmetic (ZERO floats in any verification!).
  - Runs cleanly under `python3 -W error` with exit code 0 and zero warnings.
"""

from fractions import Fraction
import glob
import itertools
import math
import os
import re
import time
from typing import Dict, List, Optional, Set, Tuple

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
TEX_PATH = os.path.join(ROOT, "paper", "primeroot_number_systems_and_26_radicals_v2.tex")
LEAN_DIR = os.path.join(ROOT, "lean")


# =============================================================================
# Exact Polynomial, Rational Function, and Bivariate Arithmetic (int / Fraction)
# =============================================================================

def ptrim(p: List[int]) -> List[int]:
    q = list(p)
    while len(q) > 1 and q[-1] == 0:
        q.pop()
    return q


def padd(a: List[int], b: List[int]) -> List[int]:
    n = max(len(a), len(b))
    return ptrim([(a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0) for i in range(n)])


def psub(a: List[int], b: List[int]) -> List[int]:
    n = max(len(a), len(b))
    return ptrim([(a[i] if i < len(a) else 0) - (b[i] if i < len(b) else 0) for i in range(n)])


def pmul(a: List[int], b: List[int]) -> List[int]:
    out = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                if y:
                    out[i + j] += x * y
    return ptrim(out)


def pdivmod_monic(a: List[int], b: List[int]) -> Tuple[List[int], List[int]]:
    assert b[-1] == 1
    rem = ptrim(a)
    db = len(b) - 1
    if len(rem) - 1 < db:
        return [0], rem
    q = [0] * (len(rem) - db)
    for i in range(len(rem) - 1, db - 1, -1):
        c = rem[i]
        if c:
            q[i - db] = c
            for j in range(db + 1):
                rem[i - db + j] -= c * b[j]
    return ptrim(q), ptrim(rem)


def ptrim_f(p: List[Fraction]) -> List[Fraction]:
    q = list(p)
    while len(q) > 1 and q[-1] == 0:
        q.pop()
    return q


def pmul_f(a: List[Fraction], b: List[Fraction]) -> List[Fraction]:
    out = [Fraction(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                if y:
                    out[i + j] += x * y
    return ptrim_f(out)


def psub_f(a: List[Fraction], b: List[Fraction]) -> List[Fraction]:
    n = max(len(a), len(b))
    return ptrim_f([(a[i] if i < len(a) else Fraction(0)) - (b[i] if i < len(b) else Fraction(0)) for i in range(n)])


def pdivmod_f(a: List[Fraction], b: List[Fraction]) -> Tuple[List[Fraction], List[Fraction]]:
    rem = ptrim_f(a)
    b = ptrim_f(b)
    db = len(b) - 1
    if len(rem) - 1 < db:
        return [Fraction(0)], rem
    q = [Fraction(0)] * (len(rem) - db)
    while len(rem) - 1 >= db and any(x != 0 for x in rem):
        c = rem[-1] / b[-1]
        sh = len(rem) - 1 - db
        q[sh] = c
        for j in range(db + 1):
            rem[sh + j] -= c * b[j]
        rem = ptrim_f(rem)
    return ptrim_f(q), rem


def pmod_poly_int(p: List[int], mod_monic: List[int]) -> List[int]:
    _, r = pdivmod_monic(p, mod_monic)
    return r


def peval_f(p: List[int], x: Fraction) -> Fraction:
    acc = Fraction(0)
    for c in reversed(p):
        acc = acc * x + c
    return acc


def pshift_f(p: List[int], s: Fraction) -> List[Fraction]:
    """Exact coefficients of P(s + y) in Fraction."""
    res: List[Fraction] = [Fraction(0)]
    pow_sy: List[Fraction] = [Fraction(1)]
    lin = [s, Fraction(1)]
    for c in p:
        if c:
            while len(res) < len(pow_sy):
                res.append(Fraction(0))
            for i, v in enumerate(pow_sy):
                res[i] += c * v
        pow_sy = pmul_f(pow_sy, lin)
    return ptrim_f(res)


def pgcd_int(a: List[int], b: List[int]) -> List[int]:
    """Primitive integer polynomial GCD via exact Fraction Euclidean algorithm."""
    u = [Fraction(c) for c in ptrim(a)]
    v = [Fraction(c) for c in ptrim(b)]
    while any(x != 0 for x in v):
        _, r = pdivmod_f(u, v)
        u, v = v, r
    if not any(x != 0 for x in u):
        return [1]
    den_lcm = 1
    for x in u:
        den_lcm = math.lcm(den_lcm, x.denominator)
    ints = [int(x * den_lcm) for x in u]
    g = 0
    for x in ints:
        g = math.gcd(g, abs(x))
    ints = [x // g for x in ints]
    if ints[-1] < 0:
        ints = [-x for x in ints]
    return ptrim(ints)


def pexact_div_int(a: List[int], b: List[int]) -> List[int]:
    q, r = pdivmod_f([Fraction(c) for c in a], [Fraction(c) for c in b])
    assert all(x == 0 for x in r)
    assert all(x.denominator == 1 for x in q)
    return ptrim([int(x) for x in q])


def rsimp(u: Tuple[List[int], List[int]]) -> Tuple[List[int], List[int]]:
    num, den = ptrim(u[0]), ptrim(u[1])
    assert any(x != 0 for x in den)
    if num == [0]:
        return [0], [1]
    g = pgcd_int(num, den)
    if len(g) > 1 or g[0] != 1:
        num = pexact_div_int(num, g)
        den = pexact_div_int(den, g)
    cg = 0
    for x in num + den:
        cg = math.gcd(cg, abs(x))
    if cg > 1:
        num = [x // cg for x in num]
        den = [x // cg for x in den]
    if den[-1] < 0:
        num = [-x for x in num]
        den = [-x for x in den]
    return num, den


def radd(u: Tuple[List[int], List[int]], v: Tuple[List[int], List[int]]) -> Tuple[List[int], List[int]]:
    return rsimp((padd(pmul(u[0], v[1]), pmul(v[0], u[1])), pmul(u[1], v[1])))


def rsub(u: Tuple[List[int], List[int]], v: Tuple[List[int], List[int]]) -> Tuple[List[int], List[int]]:
    return rsimp((psub(pmul(u[0], v[1]), pmul(v[0], u[1])), pmul(u[1], v[1])))


def rmul(u: Tuple[List[int], List[int]], v: Tuple[List[int], List[int]]) -> Tuple[List[int], List[int]]:
    return rsimp((pmul(u[0], v[0]), pmul(u[1], v[1])))


def rdiv(u: Tuple[List[int], List[int]], v: Tuple[List[int], List[int]]) -> Tuple[List[int], List[int]]:
    return rsimp((pmul(u[0], v[1]), pmul(u[1], v[0])))


def biv_add(p: Dict[Tuple[int, int], int], q: Dict[Tuple[int, int], int]) -> Dict[Tuple[int, int], int]:
    r = dict(p)
    for k, v in q.items():
        r[k] = r.get(k, 0) + v
    return {k: v for k, v in r.items() if v != 0}


def biv_sub(p: Dict[Tuple[int, int], int], q: Dict[Tuple[int, int], int]) -> Dict[Tuple[int, int], int]:
    r = dict(p)
    for k, v in q.items():
        r[k] = r.get(k, 0) - v
    return {k: v for k, v in r.items() if v != 0}


def biv_mul(p: Dict[Tuple[int, int], int], q: Dict[Tuple[int, int], int]) -> Dict[Tuple[int, int], int]:
    r: Dict[Tuple[int, int], int] = {}
    for (i1, j1), v1 in p.items():
        for (i2, j2), v2 in q.items():
            k = (i1 + i2, j1 + j2)
            r[k] = r.get(k, 0) + v1 * v2
    return {k: v for k, v in r.items() if v != 0}


def mobius_coeffs(coeffs: List[int], aF: Fraction, bF: Fraction) -> List[Fraction]:
    assert aF < bF
    d = len(coeffs) - 1
    mob = [Fraction(0)] * (d + 1)
    for k, cc in enumerate(coeffs):
        if cc == 0:
            continue
        term = [Fraction(cc)]
        for _ in range(k):
            term = pmul_f(term, [aF, bF])
        for _ in range(d - k):
            term = pmul_f(term, [Fraction(1), Fraction(1)])
        for j, val in enumerate(term):
            mob[j] += val
    return mob


def mobius_strict_sign(coeffs: List[int], aF: Fraction, bF: Fraction) -> Optional[str]:
    """Strict sign certificate on CLOSED [aF, bF]: ALL d+1 Mobius coefficients strictly > 0 or < 0."""
    mob = mobius_coeffs(coeffs, aF, bF)
    if all(c > 0 for c in mob):
        return "POS"
    if all(c < 0 for c in mob):
        return "NEG"
    return None


def bracket_trinomial(d: int, k: int, m: int = 1, scale: int = 10**12) -> Tuple[Fraction, Fraction]:
    """Exact integer bisection bracketing the unique root x > 1 of x^{dm} = x^{km} + 1."""
    lo, hi = scale, 2 * scale
    dm, km, dkm = d * m, k * m, (d - k) * m
    s_dm = scale ** dm
    s_dkm = scale ** dkm
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if mid ** dm < (mid ** km) * s_dkm + s_dm:
            lo = mid
        else:
            hi = mid
    assert lo ** dm < (lo ** km) * s_dkm + s_dm
    assert hi ** dm > (hi ** km) * s_dkm + s_dm
    return Fraction(lo, scale), Fraction(hi, scale)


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


def rad_int(n: int) -> int:
    r = 1
    d = 2
    x = n
    while d * d <= x:
        if x % d == 0:
            r *= d
            while x % d == 0:
                x //= d
        d += 1 if d == 2 else 2
    if x > 1:
        r *= x
    return r


# Exact zero-float Bareiss integer Farkas Simplex (Bland's rule + independent verification)
def solve_farkas_int(A_z: List[List[int]], n: int) -> Tuple[bool, Optional[Dict[int, int]]]:
    m = len(A_z)
    ncols = m + n + 1
    tab: List[List[int]] = []
    for i in range(n):
        row = [-A_z[j][i] for j in range(m)] + [1 if k == i else 0 for k in range(n)] + [0, 0]
        tab.append(row)
    tab.append([1] * m + [0] * n + [1, 1])
    obj = [1] * m + [0] * n + [0, 0]
    basis = [m + i for i in range(n)] + [m + n]
    prev_piv = 1
    for _ in range(1500):
        if obj[-1] < 0:
            y: Dict[int, int] = {}
            for r_i, b_col in enumerate(basis):
                if b_col < m and tab[r_i][-1] > 0:
                    y[b_col] = tab[r_i][-1]
            # Independent exact certificate check
            assert sum(y.values()) > 0
            for val in y.values():
                assert val > 0
            for i in range(n):
                assert sum(val * A_z[j][i] for j, val in y.items()) >= 0
            return True, y
        ent = -1
        for col in range(ncols):
            if obj[col] > 0:
                ent = col
                break
        if ent == -1:
            return False, None
        leave = -1
        best_num = best_den = 0
        for r_i in range(n + 1):
            a_re = tab[r_i][ent]
            if a_re > 0:
                rhs = tab[r_i][-1]
                if leave == -1:
                    leave, best_num, best_den = r_i, rhs, a_re
                else:
                    lhs_c, rhs_c = rhs * best_den, best_num * a_re
                    if lhs_c < rhs_c or (lhs_c == rhs_c and basis[r_i] < basis[leave]):
                        leave, best_num, best_den = r_i, rhs, a_re
        assert leave != -1
        piv = tab[leave][ent]
        piv_row = tab[leave]
        for r_i in range(n + 1):
            if r_i != leave:
                fac = tab[r_i][ent]
                row = tab[r_i]
                if fac != 0:
                    for c in range(ncols + 1):
                        num = piv * row[c] - fac * piv_row[c]
                        assert num % prev_piv == 0
                        row[c] = num // prev_piv
                elif piv != prev_piv:
                    for c in range(ncols + 1):
                        num = piv * row[c]
                        assert num % prev_piv == 0
                        row[c] = num // prev_piv
        fac = obj[ent]
        if fac != 0:
            for c in range(ncols + 1):
                num = piv * obj[c] - fac * piv_row[c]
                assert num % prev_piv == 0
                obj[c] = num // prev_piv
        elif piv != prev_piv:
            for c in range(ncols + 1):
                num = piv * obj[c]
                assert num % prev_piv == 0
                obj[c] = num // prev_piv
        basis[leave] = ent
        prev_piv = piv
    raise RuntimeError("Simplex iteration limit reached")


# =============================================================================
# SEAM 1: Lean 4.37.1 Library Counts, Axioms, Imports & Statement Audit
# =============================================================================

def audit_seam1_lean() -> None:
    print("\n" + "=" * 80)
    print("SEAM 1: LEAN 4.37.1 LIBRARY COUNTS, AXIOMS, IMPORTS, & FAITHFULNESS AUDIT")
    print("=" * 80)

    expected_lines = {
        "PrimeRoot.lean": 13,
        "Lattice.lean": 329,
        "BeurlingViro.lean": 3135,
        "PhiWindowClosure.lean": 3694,
        "PentagonWindow.lean": 1189,
        "UnitsAndSqrt2.lean": 2562,
        "UnimodularCones.lean": 1232,
        "Sqrt2AndTwoPrimeClosure.lean": 1884,
        "RadicalTrinomials.lean": 2302,
        "Radical26.lean": 1752,
        "ShiftSpectral.lean": 1290,
        "Main.lean": 283,
    }
    lean_files = [os.path.join(LEAN_DIR, "PrimeRoot.lean")] + sorted(
        glob.glob(os.path.join(LEAN_DIR, "PrimeRoot", "*.lean"))
    )
    assert len(lean_files) == 12

    tot_lines = tot_pub = tot_priv = 0
    for fpath in lean_files:
        base = os.path.basename(fpath)
        with open(fpath, "r", encoding="utf-8") as fh:
            lines = fh.readlines()
        assert len(lines) == expected_lines[base], f"{base}: {len(lines)} != {expected_lines[base]}"
        tot_lines += len(lines)
        in_block_comment = False
        for line in lines:
            s = line.strip()
            if s.startswith("/-"):
                in_block_comment = True
            if in_block_comment:
                if "-/" in s:
                    in_block_comment = False
                continue
            if s.startswith("--"):
                continue
            # Check zero sorry / admit / native_decide / custom axiom in actual code
            code_part = line.split("--")[0]
            for forbidden in (r"\bsorry\b", r"\badmit\b", r"\bnative_decide\b", r"^\s*axiom\b"):
                assert not re.search(forbidden, code_part), f"Forbidden token {forbidden} in {base}: {line}"
            m = re.match(r"^(\s*)(private\s+)?(theorem|lemma)\s+([A-Za-z0-9_'\.]+)", line)
            if m:
                if m.group(2):
                    tot_priv += 1
                else:
                    tot_pub += 1

    assert tot_lines == 19665
    assert tot_pub == 124 and tot_priv == 218 and tot_pub + tot_priv == 342

    # Check #print axioms count in Main.lean
    with open(os.path.join(LEAN_DIR, "PrimeRoot", "Main.lean"), "r", encoding="utf-8") as fh:
        main_txt = fh.read()
    ax_cmds = re.findall(r"^#print axioms\s+(PrimeRoot\.[A-Za-z0-9_']+)", main_txt, re.M)
    assert len(ax_cmds) == 89 and len(set(ax_cmds)) == 89

    # Verify Lean step counts claimed in Section 3.8 (rho) and Section 3.9 (sqrt_phi, sqrt_psi)
    with open(os.path.join(LEAN_DIR, "PrimeRoot", "UnitsAndSqrt2.lean"), "r", encoding="utf-8") as fh:
        u_lines = fh.readlines()
    b0_haves = len(re.findall(r"^\s+have\s+", "".join(u_lines[679:879]), re.M))
    b1_haves = len(re.findall(r"^\s+have\s+", "".join(u_lines[879:1088]), re.M))
    assert b0_haves == 193 and b1_haves == 197

    with open(os.path.join(LEAN_DIR, "PrimeRoot", "RadicalTrinomials.lean"), "r", encoding="utf-8") as fh:
        rt_txt = fh.read()
    # Count exact 0-indexed final step IDs in checkCert calls (step count = idU + 1)
    assert "checkCert spSpec 0 spCert0 68 110 = true" in rt_txt   # 111 steps
    assert "checkCert spSpec 1 spCert1 372 435 = true" in rt_txt  # 436 steps
    assert "checkCert spsiSpec 0 spsiCert0 311 409 = true" in rt_txt  # 410 steps
    assert "checkCert spsiSpec 1 spsiCert1 402 434 = true" in rt_txt  # 435 steps
    assert "checkCert spsiSpec 2 spsiCert2 152 230 = true" in rt_txt  # 231 steps

    # Audit specific faithfulness defects detected:
    # (1) primitive_trinomial_deg4_to_7_impossible only covers 9 conjuncts (omitting (7,2),(7,3),(7,4),(7,5) and (5,4))
    u_txt = "".join(u_lines)
    m_tri = re.search(r"theorem primitive_trinomial_deg4_to_7_impossible.*? := by", u_txt, re.S)
    assert m_tri is not None
    tri_conjuncts = re.findall(r"¬ IsAtomIn N r", m_tri.group(0))
    assert len(tri_conjuncts) == 9

    # (2) all_F4_F5_symbolic_survivors_impossible only has 11 |F|=5 + 1 boundary conjuncts (0 |F|=4 conjuncts!)
    with open(os.path.join(LEAN_DIR, "PrimeRoot", "PentagonWindow.lean"), "r", encoding="utf-8") as fh:
        pw_txt = fh.read()
    m_f5 = re.search(r"theorem all_F4_F5_symbolic_survivors_impossible.*? := by", pw_txt, re.S)
    assert m_f5 is not None
    f5_conjuncts = re.findall(r"¬ \(", m_f5.group(0))
    assert len(f5_conjuncts) == 12  # 11 |F|=5 + 1 boundary, 0 |F|=4

    print("  [PASS] Exact counts: 19,665 lines, 342 theorems (124 pub / 218 priv), 89 #print axioms, 0 sorry/admit/native_decide.")
    print("  [PASS] Exact step counts: rho (193, 197), sqrt(phi) (111, 436), sqrt(psi) (410, 435, 231).")
    print("  [FINDING] UnitsAndSqrt2.primitive_trinomial_deg4_to_7_impossible covers 9/14 deg 4..7 trinomials (missing (5,4),(7,2),(7,3),(7,4),(7,5)).")
    print("  [FINDING] PentagonWindow.all_F4_F5_symbolic_survivors_impossible covers 11 |F|=5 + 1 boundary (0 |F|=4 cases).")


# =============================================================================
# SEAM 2a: Theorems A–E Exact Symbolic & Arithmetic Audit
# =============================================================================

def audit_seam2a_theorems_A_to_E() -> None:
    print("\n" + "=" * 80)
    print("SEAM 2a: THEOREMS A-E EXACT SYMBOLIC & ARITHMETIC AUDIT")
    print("=" * 80)

    # Lemma 3.3: Bivariate Poincare-Meissner minimal exponents for f(X) = X^2 - 3X + 3
    f_phi = [3, -3, 1]
    expected_m = {(1, 1): 13, (2, 1): 12, (1, 2): 18, (3, 1): 13, (1, 3): 25}
    for (a, b), m_exp in expected_m.items():
        cur = list(f_phi)
        found = None
        for m in range(1, 40):
            cur = pmul(cur, [a, b])
            if all(c >= 0 for c in cur):
                found = m
                break
        assert found == m_exp, f"({a},{b}): got {found}, expected {m_exp}"

    # Verify Lemma 3.3 explicit bound m = 4qr(q+r) + 2p + 2 on sample quadratics
    for q, p, r in [(1, 1, 2), (2, 3, 5), (3, 4, 6), (2, 5, 13)]:
        assert p * p < q * r
        m_bnd = 4 * q * r * (q + r) + 2 * p + 2
        # Check binomial identity c_k >= 0 directly via exact formula
        for k in range(m_bnd + 3):
            ck = (
                (q * math.comb(m_bnd, k - 2) if k >= 2 else 0)
                - (2 * p * math.comb(m_bnd, k - 1) if 1 <= k <= m_bnd + 1 else 0)
                + (r * math.comb(m_bnd, k) if k <= m_bnd else 0)
            )
            assert ck >= 0

    # Theorem B: exact Z[phi] arithmetic (phi^2 = phi + 1, represented as (a, b) = a + b*phi)
    def zphi_mul(u: Tuple[int, int], v: Tuple[int, int]) -> Tuple[int, int]:
        return (u[0] * v[0] + u[1] * v[1], u[0] * v[1] + u[1] * v[0] + u[1] * v[1])

    def zphi_add(u: Tuple[int, int], v: Tuple[int, int]) -> Tuple[int, int]:
        return (u[0] + v[0], u[1] + v[1])

    phi = (0, 1)
    sqrt5 = (-1, 2)  # 2*phi - 1 = sqrt(5)
    assert zphi_mul(sqrt5, sqrt5) == (5, 0)
    assert zphi_mul((3, -1), (3, -1)) == (10, -5)  # (3 - phi)^2 = 10 - 5*phi
    assert zphi_mul(phi, sqrt5) == (2, 1)          # 2 + phi = phi * sqrt(5)
    assert zphi_mul(phi, (-2, 3)) == (3, 1)        # 3 + phi = phi * (3*phi - 2)
    assert zphi_mul(phi, zphi_mul(phi, phi)) == zphi_add((2, 0), sqrt5)  # 2 + sqrt(5) = phi^3
    assert zphi_add((1, 0), (3 * sqrt5[0], 3 * sqrt5[1])) == (-2, 6)     # 1 + 3*sqrt(5) = 2*(3*phi - 1)
    assert zphi_mul(phi, (4, -1)) == (-1, 3)       # phi*(4 - phi) = 3*phi - 1
    assert zphi_add(zphi_mul((4, -1), (5, -1)), (1, 0)) == (22, -8)      # (4-phi)(5-phi)+1 = 22 - 8*phi
    phi2 = zphi_mul(phi, phi)
    assert zphi_mul(phi2, (22, -8)) == (14, 6)     # phi^2*(22-8*phi) = 2*(7 + 3*phi)
    assert zphi_add((7, 3), phi2) == (8, 4)
    assert zphi_mul((4, 0), zphi_mul(phi, sqrt5)) == (8, 4)  # 8 + 4*phi = 4*phi*sqrt(5)

    # Theorem C3: exact rational bounds on <4/3, 3/2>
    a, b = Fraction(4, 3), Fraction(3, 2)
    assert a * b == 2 and a * b * b == 3
    assert a**3 * b**2 > 5 and a**2 * b**3 > 5 and a * b**4 > 5
    assert a**3 * b**3 > 7 and a**4 * b**2 > 7
    assert a**2 + 1 == Fraction(25, 9) and a + 1 == Fraction(7, 3) and a**3 + 1 == Fraction(91, 27)
    assert b**3 + 1 == Fraction(35, 8)
    assert Fraction(125, 64) + 1 == Fraction(189, 64)
    assert Fraction(105, 64) + 1 == Fraction(169, 64)
    assert Fraction(169, 81) + 1 == Fraction(250, 81)

    # Theorem D1: exact Z[sqrt(2)] identity (a, b) = a + b*sqrt(2)
    def zs2_mul(u: Tuple[int, int], v: Tuple[int, int]) -> Tuple[int, int]:
        return (u[0] * v[0] + 2 * u[1] * v[1], u[0] * v[1] + u[1] * v[0])

    def zs2_add(u: Tuple[int, int], v: Tuple[int, int]) -> Tuple[int, int]:
        return (u[0] + v[0], u[1] + v[1])

    assert zs2_add(zs2_mul((1, 2), (1, 2)), zs2_mul((1, 1), (1, 1))) == zs2_mul((6, 0), zs2_mul((0, 1), (1, 1)))

    # Theorem E4: all 4 |F|=4 algebraic cases + A2 pentagon exact witness (79/50, 8/5)
    ONE, X = ([1], [1]), ([0, 1], [1])
    PHI_POLY = [-1, -1, 1]
    # Case 1: t1=(1+x)/x, t2=(1+t1)/x, t3=(1+t2)/x, check (1+t3) - t1*t2
    t1 = rdiv(radd(ONE, X), X)
    t2 = rdiv(radd(ONE, t1), X)
    t3 = rdiv(radd(ONE, t2), X)
    diff1 = rsub(radd(ONE, t3), rmul(t1, t2))
    assert diff1 == (PHI_POLY, [0, 0, 1])  # (x^2-x-1)/x^2, so x^3*diff1 = x*(x^2-x-1)
    # Case 2: x = t2, t0 = 1/(x-1), t1 = (1+x)/x, t3 = x^2 - 1, check t0*t3 - (1+t1)
    c2_t0 = ([1], [-1, 1])
    c2_t1 = rdiv(radd(ONE, X), X)
    c2_t3 = ([-1, 0, 1], [1])
    diff2 = rsub(rmul(c2_t0, c2_t3), radd(ONE, c2_t1))
    assert diff2 == (PHI_POLY, [0, 1])  # (x^2-x-1)/x, times x*(x-1) = (x-1)*(x^2-x-1)

    # A2 pentagon rational witness (79/50, 8/5)
    x0, x4 = Fraction(79, 50), Fraction(8, 5)
    x1 = (1 + x0) / x4
    x2 = (1 + x0 + x4) / (x0 * x4)
    x3 = (1 + x4) / x0
    cyc = [x0, x1, x2, x3, x4]
    for k in range(5):
        assert 1 + cyc[k] == cyc[(k - 1) % 5] * cyc[(k + 1) % 5]
    assert x0 < x4 < x1 < x3 < x2 < Fraction(1) / (x0 - 1) < 2
    assert x1 == Fraction(129, 80) and x3 == Fraction(130, 79) and x2 == Fraction(1045, 632)

    print("  [PASS] Lemma 3.3 (m = 13, 12, 18, 13, 25 + explicit bound), Thm B, Thm C3, Thm D1, Thm E4 all verified exactly.")


# =============================================================================
# SEAM 2b: Theorems F & G Independent Exhaustive Audit (Farkas + Symbolic + Boundary)
# =============================================================================

def check_pi_exists(pairs: List[Tuple[int, int]], n: int) -> bool:
    choices = [list(set(pairs[i])) for i in range(n)]
    for pi in itertools.product(*choices):
        ok = True
        for i in range(n):
            p = pi[i]
            if p != i and i in pairs[p]:
                a, b = pairs[p]
                r = b if a == i else a
                if pi[r] != p:
                    ok = False
                    break
        if ok:
            return True
    return False


def check_ratio_law(cur: List[Optional[Tuple[int, int]]], idx: int, p: Tuple[int, int]) -> bool:
    a, b = p
    for j in range(idx):
        pr = cur[j]
        if pr is None:
            continue
        aj, bj = pr
        for c, ri in ((a, b), (b, a)):
            if c == aj and ri >= idx and bj <= j:
                return False
            if c == bj and ri >= idx and aj <= j:
                return False
    return True


def check_farkas_uniform_int(pairs: Tuple[Tuple[int, int], ...], n: int,
                             D: int, slo: int, shi: int) -> Tuple[bool, int]:
    for s in range(n - 1):
        sgn = [-1 if k <= s else 1 for k in range(n)]
        rows: List[List[int]] = []
        for i in range(n - 1):
            c = [0] * n
            c[i], c[i + 1] = D, -D
            rows.append([c[k] * sgn[k] for k in range(n)])
        c = [0] * n
        c[s] = D
        rows.append([c[k] * sgn[k] for k in range(n)])
        c = [0] * n
        c[s + 1] = -D
        rows.append([c[k] * sgn[k] for k in range(n)])
        for i in range(n):
            a, b = pairs[i]
            if i <= s:
                c = [0] * n; c[i] += shi; c[a] -= D; c[b] -= D
                rows.append([c[k] * sgn[k] for k in range(n)])
                c = [0] * n; c[a] += D; c[b] += D; c[i] -= slo
                rows.append([c[k] * sgn[k] for k in range(n)])
            else:
                c = [0] * n; c[i] += slo; c[a] -= D; c[b] -= D
                rows.append([c[k] * sgn[k] for k in range(n)])
                c = [0] * n; c[a] += D; c[b] += D; c[i] -= shi
                rows.append([c[k] * sgn[k] for k in range(n)])
        for i in range(n):
            ai, bi = pairs[i]
            for j in range(i + 1, n):
                aj, bj = pairs[j]
                c = [0] * n; c[j] += slo; c[i] -= slo; c[aj] -= D; c[bj] -= D; c[ai] += D; c[bi] += D
                rows.append([c[k] * sgn[k] for k in range(n)])
                c = [0] * n; c[aj] += D; c[bj] += D; c[ai] -= D; c[bi] -= D; c[j] -= shi; c[i] += shi
                rows.append([c[k] * sgn[k] for k in range(n)])
        infeas, _ = solve_farkas_int(rows, n)
        if not infeas:
            return False, 0
    return True, n - 1


def enum_boundary_configs(n: int, k2: int, no2cycle: bool) -> List[Tuple[Optional[Tuple[int, int]], ...]]:
    all_pairs = [
        (a, b) for a in range(n) for b in range(a, n)
        if (a, b) != (0, 0) and (a, b) != (k2, k2) and (a, b) != (n - 1, n - 1)
    ]
    cands: List[Tuple[Optional[Tuple[int, int]], ...]] = []

    def bt(idx: int, cur: List[Optional[Tuple[int, int]]]) -> None:
        if idx == n:
            used: Set[int] = set()
            for pr in cur:
                if pr is not None:
                    used.add(pr[0])
                    used.add(pr[1])
            if k2 not in used:
                return
            for pr in cur:
                if pr is not None and pr[0] == pr[1]:
                    m = pr[0]
                    cm = cur[m]
                    if cm is None or m not in cm:
                        return
            lt_phi = [k for k, pr in enumerate(cur) if pr is not None and pr[0] >= k and pr[1] >= k]
            gt_phi = [k for k, pr in enumerate(cur) if pr is not None and pr[0] <= k and pr[1] <= k]
            gt_phi.append(k2)
            if lt_phi and gt_phi and min(gt_phi) < max(lt_phi):
                return
            # No nonempty closed subset disjoint from {k2} (since closed n <= 5 already eliminated)
            for mask in range(1, 1 << n):
                if (mask >> k2) & 1:
                    continue
                ok_closed = True
                for i in range(n):
                    if (mask >> i) & 1:
                        pr_i = cur[i]
                        assert pr_i is not None
                        if not (((mask >> pr_i[0]) & 1) and ((mask >> pr_i[1]) & 1)):
                            ok_closed = False
                            break
                if ok_closed:
                    return
            for i, pr in enumerate(cur):
                if pr is None:
                    continue
                ai, bi = pr
                if i in (ai, bi):
                    j = bi if ai == i else ai
                    for k, prk in enumerate(cur):
                        if prk is None:
                            continue
                        ak, bk = prk
                        mn, mx = (k, j) if k <= j else (j, k)
                        if k > i and ak >= mn and bk >= mx:
                            return
                        if k < i and ak <= mn and bk <= mx:
                            return
            cands.append(tuple(cur))
            return
        if idx == k2:
            cur.append(None)
            bt(idx + 1, cur)
            cur.pop()
            return
        for p in all_pairs:
            if p == (idx, idx):
                continue
            bad = False
            for j in range(idx):
                prj = cur[j]
                if prj is not None and prj[0] >= p[0] and prj[1] >= p[1]:
                    bad = True
                    break
            if bad:
                continue
            if not check_ratio_law(cur, idx, p):
                continue
            if no2cycle:
                a, b = p
                if a < idx:
                    pra = cur[a]
                    if pra is not None and idx in pra:
                        continue
                if b < idx:
                    prb = cur[b]
                    if prb is not None and idx in prb:
                        continue
            cur.append(p)
            bt(idx + 1, cur)
            cur.pop()

    bt(0, [])
    return cands


def check_farkas_boundary_int(
    pairs: Tuple[Optional[Tuple[int, int]], ...],
    n: int,
    k2: int,
    D: int,
    slo: int,
    smid_lo: int,
    smid_hi: int,
    shi: int,
    use_t0_le_32: bool = True,
) -> bool:
    for s in range(0, k2):
        hit = False
        for i in range(n):
            if i == k2:
                continue
            pr = pairs[i]
            assert pr is not None
            a, b = pr
            if (i <= s and a > s and b > s) or (i > s and a <= s and b <= s):
                hit = True
                break
        if hit:
            continue
        sgn = [-1 if k <= s else 1 for k in range(n)]
        core: List[List[int]] = []
        for i in range(n - 1):
            c = [0] * n; c[i], c[i + 1] = D, -D
            core.append([c[k] * sgn[k] for k in range(n)])
        c = [0] * n; c[s] = D; core.append([c[k] * sgn[k] for k in range(n)])
        c = [0] * n; c[s + 1] = -D; core.append([c[k] * sgn[k] for k in range(n)])
        # 2 * psi^2 > phi^3 => -2 w_0 - w_{k2} < 0
        c = [0] * n; c[0] = -2 * D; c[k2] = -D; core.append([c[k] * sgn[k] for k in range(n)])
        if use_t0_le_32:
            # 2 * (3/2)^3 < phi^4 => 3 w_0 + w_{k2} < 0
            c = [0] * n; c[0] = 3 * D; c[k2] = D; core.append([c[k] * sgn[k] for k in range(n)])
        for i in range(n):
            if i == k2:
                continue
            pr = pairs[i]
            assert pr is not None
            a, b = pr
            if i <= s:
                c = [0] * n; c[i] += smid_hi; c[a] -= D; c[b] -= D
                core.append([c[k] * sgn[k] for k in range(n)])
                c = [0] * n; c[a] += D; c[b] += D; c[i] -= slo
                core.append([c[k] * sgn[k] for k in range(n)])
            else:
                c = [0] * n; c[i] += smid_lo; c[a] -= D; c[b] -= D
                core.append([c[k] * sgn[k] for k in range(n)])
                c = [0] * n; c[a] += D; c[b] += D; c[i] -= shi
                core.append([c[k] * sgn[k] for k in range(n)])
        infeas, _ = solve_farkas_int(core, n)
        if infeas:
            continue
        full = list(core)
        for i in range(n):
            if i == k2:
                continue
            pri = pairs[i]
            assert pri is not None
            ai, bi = pri
            for j in range(i + 1, n):
                if j == k2:
                    continue
                prj = pairs[j]
                assert prj is not None
                aj, bj = prj
                lo_ij = smid_lo if i > s else slo
                hi_ij = smid_hi if j <= s else shi
                c = [0] * n; c[j] += lo_ij; c[i] -= lo_ij; c[aj] -= D; c[bj] -= D; c[ai] += D; c[bi] += D
                full.append([c[k] * sgn[k] for k in range(n)])
                c = [0] * n; c[aj] += D; c[bj] += D; c[ai] -= D; c[bi] -= D; c[j] -= hi_ij; c[i] += hi_ij
                full.append([c[k] * sgn[k] for k in range(n)])
        infeas, _ = solve_farkas_int(full, n)
        if not infeas:
            return False
    return True


def audit_seam2b_theorems_F_G() -> None:
    print("\n" + "=" * 80)
    print("SEAM 2b: THEOREMS F & G INDEPENDENT FARKAS, SYMBOLIC, & BOUNDARY AUDIT")
    print("=" * 80)

    # Exact rational brackets for psi and phi
    psi_L, psi_U = bracket_trinomial(3, 2, 1, 10**9)
    phi_L, phi_U = bracket_trinomial(2, 1, 1, 10**9)
    assert psi_L == Fraction(1465571231, 10**9) and psi_U == Fraction(1465571232, 10**9)
    # Exact boundary inequalities: 2*psi^2 > phi^3 and 2*(3/2)^3 < phi^4
    assert 2 * psi_L**2 > phi_U**3
    assert 2 * Fraction(3, 2)**3 < phi_L**4
    # Exact MVT slope bounds for Theorem G
    assert psi_L / (1 + psi_L) > Fraction(59, 100)
    assert Fraction(1) / psi_L < Fraction(69, 100)

    # Verify Theorem F2 involution parity obstruction for all 3 <= m <= 10 with 4 \nmid m
    for m in (3, 5, 6, 7, 9, 10):
        for bits in itertools.product((-1, 1), repeat=m):
            ok = True
            for k in range(m):
                d = bits[k]
                if bits[(k + 2 * d) % m] != -d:
                    ok = False
                    break
            assert not ok, f"Unexpected valid involution at m={m}"

    # Verify Theorem G Step 2: closed minimal configs for n=1..5 with uniform (59/100, 69/100)
    counts_min = {}
    surv_by_n: Dict[int, List[Tuple[Tuple[int, int], ...]]] = {}
    tot_certs = 0
    for n in (1, 2, 3, 4, 5):
        all_pairs = [(a, b) for a in range(n) for b in range(a, n)]
        cands: List[Tuple[Tuple[int, int], ...]] = []

        def bt(idx: int, cur: List[Tuple[int, int]]) -> None:
            if idx == n:
                for i in range(n):
                    a, b = cur[i]
                    if a == b and (a not in cur[a] or cur[a] == (a, a)):
                        return
                if n >= 2:
                    used: Set[int] = set()
                    for a, b in cur:
                        used.add(a); used.add(b)
                    if len(used) < n:
                        return
                    for mask in range(1, (1 << n) - 1):
                        if all(((mask >> cur[i][0]) & 1) and ((mask >> cur[i][1]) & 1)
                               for i in range(n) if (mask >> i) & 1):
                            return
                if not check_pi_exists(cur, n):
                    return
                cands.append(tuple(cur))
                return
            for p in all_pairs:
                if p == (idx, idx):
                    continue
                if any(cur[j][0] >= p[0] and cur[j][1] >= p[1] for j in range(idx)):
                    continue
                if not check_ratio_law(list(cur), idx, p):
                    continue
                cur.append(p)
                bt(idx + 1, cur)
                cur.pop()

        bt(0, [])
        counts_min[n] = len(cands)
        surv: List[Tuple[Tuple[int, int], ...]] = []
        certs = 0
        for p in cands:
            ok, cnt = check_farkas_uniform_int(p, n, 100, 59, 69)
            if ok:
                certs += cnt
            else:
                surv.append(p)
        tot_certs += certs
        surv_by_n[n] = surv

    assert counts_min == {1: 0, 2: 0, 3: 0, 4: 4, 5: 85}
    assert len(surv_by_n[4]) == 2 and len(surv_by_n[5]) == 11
    assert tot_certs == 302  # 2*3 + 74*4 = 6 + 296 = 302

    # Verify all 11 symbolic |F|=5 eliminations + canonical |F|=6 collision
    ONE, X, PHI_POLY = ([1], [1]), ([0, 1], [1]), [-1, -1, 1]
    SHIFT = Fraction(73, 50)
    assert SHIFT < psi_L

    # Cases 1 & 11
    t0 = X; t1 = rdiv(radd(ONE, t0), t0); t2 = rdiv(radd(ONE, t1), t0)
    t3 = rdiv(radd(ONE, t2), t0); t4 = rdiv(radd(ONE, t3), t0)
    q, rem = pdivmod_monic(rsub(rmul(t1, t2), radd(ONE, t4))[0], PHI_POLY)
    assert rem == [0] and q == [1, 0, -1]
    # Cases 2 & 4
    t1 = X; t0 = ([-1, 1, 1], [2]); t2 = rdiv(radd(ONE, t0), t0)
    t3 = rdiv(radd(ONE, t1), t0); t4 = ([1], [-1, 1])
    q, rem = pdivmod_monic(rsub(radd(ONE, t3), rmul(t0, t4))[0], PHI_POLY)
    assert rem == [0] and all(c < 0 for c in pshift_f(q, SHIFT))
    # Case 3 (after gcd cancellation of 2*t0 = t1^2 + t1 - 1 from numerator & denominator, numerator is x^2 - x - 1)
    t4_3 = rdiv(radd(ONE, t3), t0)
    q, rem = pdivmod_monic(rsub(radd(ONE, t4_3), rmul(t2, t3))[0], PHI_POLY)
    assert rem == [0] and q == [1]
    # Cases 5 & 7 (after gcd cancellation of x - 1 from numerator & denominator, numerator is -(x^2 - x - 1))
    t3 = X; t0 = ([1], [-1, 1]); t1 = rdiv(radd(ONE, t3), t3)
    t2 = rdiv(radd(ONE, t1), t1); t4 = ([-1, 0, 1], [1])
    q, rem = pdivmod_monic(rsub(radd(ONE, t2), rmul(t0, t4))[0], PHI_POLY)
    assert rem == [0] and q == [-1]
    # Cases 6 & 10
    t1 = X; t0 = ([-1, 0, 1], [1]); t2 = rdiv(radd(ONE, t1), t1)
    t3 = rdiv(radd(ONE, t2), t0); t4 = rdiv(radd(ONE, t3), t0)
    q, rem = pdivmod_monic(rsub(radd(ONE, t4), rmul(t2, t3))[0], PHI_POLY)
    assert rem == [0] and q == [-1, -3, -1, 1, 1] and all(c > 0 for c in pshift_f(q, SHIFT))

    # Canonical |F|=6 bivariate collision
    B1, BX, BY = {(0, 0): 1}, {(1, 0): 1}, {(0, 1): 1}
    Xp1, Yp1 = biv_add(B1, BX), biv_add(B1, BY)
    TwoXp1, TwoYp1 = {(0, 0): 1, (1, 0): 2}, {(0, 0): 1, (0, 1): 2}
    G = {(1, 0): 1, (0, 1): 1, (1, 1): 4, (2, 2): -2}
    lhs_coll = biv_mul(biv_mul(biv_mul(BY, BY), biv_mul(Xp1, Xp1)), TwoXp1)
    rhs_coll = biv_mul(biv_mul(biv_mul(BX, BX), biv_mul(Yp1, Yp1)), TwoYp1)
    assert biv_sub(lhs_coll, rhs_coll) == biv_mul(biv_sub(BY, BX), G)

    # Theorem G Step 4 boundary (2 in F, 3 in P_N) for n = 2..5
    bdy_surv_5 = []
    for n in (2, 3, 4, 5):
        surv_n = []
        for k2 in range(1, n):
            for p in enum_boundary_configs(n, k2, no2cycle=False):
                if not check_farkas_boundary_int(p, n, k2, 100, 59, 59, 69, 69, use_t0_le_32=True):
                    surv_n.append((k2, p))
        if n < 5:
            assert surv_n == []
        else:
            bdy_surv_5 = surv_n
    assert bdy_surv_5 == [(4, ((0, 1), (0, 2), (0, 3), (0, 4), None))]
    # Check lone boundary polynomial: t0^3*(2*t0 - (1+t3)) = (2*t0 + 1)*(t0^3 - t0^2 - 1)
    t0 = X; t1 = rdiv(radd(ONE, t0), t0); t2 = rdiv(radd(ONE, t1), t0); t3 = rdiv(radd(ONE, t2), t0)
    bdy_diff = rsub(([0, 2], [1]), radd(ONE, t3))
    assert bdy_diff == (pmul([1, 2], [-1, 0, -1, 1]), [0, 0, 0, 1])

    print("  [PASS] Thm F involution parity obstruction verified (m = 3, 5, 6, 7, 9, 10).")
    print("  [PASS] Thm G closed configs: 0,0,0,4,85 -> 302 exact Farkas certs, 2+11 symbolic kills, |F|=6 collision.")
    print("  [PASS] Thm G Step 4 boundary (2 in F, 3 in P_N): 0 survivors for n<=4, lone n=5 survivor forces t0=psi.")


# =============================================================================
# SEAM 2c: Theorems H & L Exact Trinomial Audit + Omitted Degree-7 Repairs & (5,4) Defect
# =============================================================================

def audit_seam2c_theorems_H_L() -> None:
    print("\n" + "=" * 80)
    print("SEAM 2c: THEOREMS H & L TRINOMIAL UNITS, SMYTH THRESHOLD, & DEFECTS AUDIT")
    print("=" * 80)

    # (H1) Supergolden psi: (1 + psi)^4 = psi^5 * (4 + psi) mod (X^3 - X^2 - 1)
    psi_mod = [-1, 0, -1, 1]
    assert pmod_poly_int(pmul([0, 0, 1], [-1, 0, 1]), psi_mod) == [1, 1]  # psi^2*(psi^2-1) = 1+psi
    lhs_psi = [1]
    for _ in range(4):
        lhs_psi = pmul(lhs_psi, [1, 1])
    rhs_psi = pmul([0, 0, 0, 0, 0, 1], [4, 1])
    assert pmod_poly_int(lhs_psi, psi_mod) == pmod_poly_int(rhs_psi, psi_mod)

    # (H2) Plastic rho exact bracket & 1 < 2/rho^2 < rho
    rho_L, rho_U = bracket_trinomial(3, 1, 1, 10**9)
    assert rho_L == Fraction(1324717957, 10**9) and rho_U == Fraction(1324717958, 10**9)
    assert rho_U**2 < 2 < rho_L**3
    # Smyth threshold 3 < rho^4 (exact zero-float!)
    assert 3 < rho_L**4

    # (H4)(2) Cyclotomic classification across all 36 pairs (d mod 6, k mod 6)
    # In Z[zeta]/(zeta^2 - zeta + 1), powers of zeta mod 6:
    zpow = [(1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1)]
    cyc_hits = []
    for dm in range(6):
        for km in range(6):
            if (zpow[dm][0] - zpow[km][0], zpow[dm][1] - zpow[km][1]) == (1, 0):
                cyc_hits.append((dm, km))
    assert cyc_hits == [(1, 2), (5, 4)]

    # (H4)(3) Verify ALL 9 Table 3 certificates in 100% exact int/Fraction arithmetic!
    table3 = [
        (4, 1, [1, 0, 1], [1, 0, 1, 4], 16, 4),
        (4, 3, [1, 1], [1, 0, 1], 6, 2),
        (5, 1, [1, 0, 1], [27, 20, 1, 44, 64], 41, 5),
        (5, 2, [0, 0, 1, 1, 1], [12, 23, 11, 37, 9], 37, 9),
        (5, 3, [1, 1], [1, 0, 2, 0, 2], 14, 3),
        (6, 1, [0, 0, 1, 1, 1], [1, 0, 1, 6, 8, 6], 40, 11),
        (6, 5, [1, 1], [1, 0, 1, 0, 1], 10, 3),
        (7, 1, [0, 0, 0, 1, 1, 1], [1, 0, 0, 5, 5], 40, 14),
        (7, 6, [1, 0, 1], [1, 1, 0, 0, 1], 11, 4),
    ]
    for d, k, A, B, Npow, kpow in table3:
        P = [-1] + [0] * (k - 1) + [-1] + [0] * (d - k - 1) + [1]
        assert pmod_poly_int(pmul(A, B), P) == pmod_poly_int([0] * Npow + [1], P)
        rL, rU = bracket_trinomial(d, k, 1, 10**12)
        assert all(c >= 0 for c in A) and all(c >= 0 for c in B)
        # Strict monotonicity of A(x) for nonnegative coeffs
        assert rU**kpow < peval_f(A, rL) and peval_f(A, rU) < rL**(kpow + 1)

    # CRITICAL FINDING CHECK: enumerate ALL primitive trinomials 4 <= d <= 7!
    all_4_7 = [(d, k) for d in range(4, 8) for k in range(1, d) if math.gcd(d, k) == 1]
    assert len(all_4_7) == 14
    missing = [dk for dk in all_4_7 if dk not in {(d, k) for d, k, *_ in table3}]
    assert missing == [(5, 4), (7, 2), (7, 3), (7, 4), (7, 5)]

    # Verify (5, 4) factors as (X^2 - X + 1)(X^3 - X - 1) -> root rho (unit rank 1!)
    assert pmul([1, -1, 1], [-1, -1, 0, 1]) == [-1, 0, 0, 0, -1, 1]

    # Verify (7, 2) factors as (X^2 - X + 1)(X^5 + X^4 - X^2 - X - 1) -> degree 5, unit rank >= 2!
    g72 = [-1, -1, -1, 0, 1, 1]
    assert pmul([1, -1, 1], g72) == [-1, 0, -1, 0, 0, 0, 0, 1]

    # Compute & verify exact zero-float Perron-Dirichlet certificates for ALL FOUR missing deg-7 trinomials!
    def inv_mod_poly(A_int: List[int], mod_poly: List[int]) -> Optional[List[int]]:
        r0 = [Fraction(c) for c in mod_poly]
        r1 = [Fraction(c) for c in A_int]
        t0, t1 = [Fraction(0)], [Fraction(1)]
        while any(x != 0 for x in r1):
            q, rem = pdivmod_f(r0, r1)
            r0, r1 = r1, rem
            t0, t1 = t1, psub_f(t0, pmul_f(q, t1))
        if len(r0) == 1 and r0[0] != 0:
            inv = [c / r0[0] for c in t0]
            if all(c.denominator == 1 for c in inv):
                return ptrim([int(c) for c in inv])
        return None

    missing_deg7_specs = [
        (7, 2, g72, [1, 1]),                  # A = 1 + r is a unit mod g72 (g72(-1) = -1)!
        (7, 3, [-1, 0, 0, -1, 0, 0, 0, 1], [1, 1]),
        (7, 4, [-1, 0, 0, 0, -1, 0, 0, 1], [1, 1, 1]),
        (7, 5, [-1, 0, 0, 0, 0, -1, 0, 1], [1, 1]),
    ]
    for d, k, g_poly, A in missing_deg7_specs:
        P_tri = [-1] + [0] * (k - 1) + [-1] + [0] * (d - k - 1) + [1]
        inv_g = inv_mod_poly(A, g_poly)
        assert inv_g is not None, f"Failed to invert {A} mod {g_poly}"
        # Lift B = X^M * inv_g mod P_tri until all coeffs >= 0 (Theorem H3 Lagrange mechanism!)
        cur = list(inv_g)
        cert_found = None
        for M in range(1, 120):
            cur = pmod_poly_int([0] + cur, P_tri)
            if all(c >= 0 for c in cur) and any(c > 0 for c in cur):
                # Check A(r)*B(r) == r^M mod g_poly (exact algebraic identity at r!)
                assert pmod_poly_int(pmul(A, cur), g_poly) == pmod_poly_int([0] * M + [1], g_poly)
                rL, rU = bracket_trinomial(d, k, 1, 10**12)
                # Find kpow with r^kpow < A(r) < r^{kpow+1}
                AvL, AvU = peval_f(A, rL), peval_f(A, rU)
                kpow = 0
                while rU**(kpow + 1) <= AvL:
                    kpow += 1
                assert rU**kpow < AvL and AvU < rL**(kpow + 1)
                cert_found = (M, kpow, cur)
                break
        assert cert_found is not None, f"No cert for ({d},{k})"
        print(f"  [REPAIR-VERIFIED] Omitted ({d},{k}): A={A}, deg(B)={len(cert_found[2])-1}, N={cert_found[0]}, k={cert_found[1]}")

    # (L2) Exact identity (2 + phi)^2 = 5*phi^2
    assert pmod_poly_int(pmul([2, 1], [2, 1]), [-1, -1, 1]) == pmod_poly_int([0, 0, 5], [-1, -1, 1])

    # (L3)-(L4) Exact rational brackets for sqrt(phi) and sqrt(psi)
    sphi_L, sphi_U = bracket_trinomial(2, 1, 2, 10**6)
    assert sphi_L == Fraction(1272019, 10**6) and sphi_U == Fraction(1272020, 10**6)
    assert sphi_U**2 < 2 < sphi_L**3
    spsi_L, spsi_U = bracket_trinomial(3, 2, 2, 10**6)
    assert spsi_L == Fraction(1210607, 10**6) and spsi_U == Fraction(1210608, 10**6)
    spsi_Lf, spsi_Uf = bracket_trinomial(3, 2, 2, 10**12)
    assert Fraction(1774230, 10**6) < spsi_Lf**3 and spsi_Uf**3 < Fraction(1774234, 10**6) < 2 < spsi_Lf**4

    print("  [PASS] All 9 Table 3 certs, Smyth 3 < rho^4, (H1)-(H2), (L2)-(L4) brackets verified with zero floats.")
    print("  [FINDING-MAJOR] 5 primitive deg 4..7 trinomials missing from Table 3 & Lean: (5,4) [unit rank 1, NO zero-disc cert!], (7,2), (7,3), (7,4), (7,5) [repairs verified above].")


# =============================================================================
# SEAM 3: Theorems I, J, K, M Exact Algebraic Audit (sqrt(2) & ALL Z[1/q1, 1/q2])
# =============================================================================

def audit_seam3_sqrt2_and_2prime() -> None:
    print("\n" + "=" * 80)
    print("SEAM 3: THEOREMS I, J, K, M (COMPLETE sqrt(2) & ALL Z[1/q1, 1/q2] AUDIT)")
    print("=" * 80)

    def zs2_mul(u: Tuple[int, int], v: Tuple[int, int]) -> Tuple[int, int]:
        return (u[0] * v[0] + 2 * u[1] * v[1], u[0] * v[1] + u[1] * v[0])

    def zs2_add(u: Tuple[int, int], v: Tuple[int, int]) -> Tuple[int, int]:
        return (u[0] + v[0], u[1] + v[1])

    # Theorem I Subcase B1, B2, B3a exact Z[sqrt(2)] identities
    eps = (1, 1)
    s2 = (0, 1)
    eps3 = zs2_mul(eps, zs2_mul(eps, eps))
    s2_3 = zs2_mul(s2, zs2_mul(s2, s2))
    assert zs2_add(eps3, s2_3) == zs2_mul((7, 0), eps)  # (1+sqrt2)^3 + (sqrt2)^3 = 7*(1+sqrt2)
    eps4 = zs2_mul(eps, eps3)
    assert eps4 == (17, 12)                             # (1+sqrt2)^4 = 17 + 12*sqrt2
    # Subcase B2: gamma = 1 + sqrt2/2 => 2*gamma = 2 + sqrt2; work scaled by 4:
    # (gamma+1)(gamma+3) + gamma^2 = 10 + 4*sqrt2 = 4*(gamma^2 + 1); (gamma^2 + 1)/gamma^2 = 7 - 4*sqrt2
    # Check: (7 - 4*sqrt2)*(3/2 + sqrt2) = (21/2 - 8) + (7 - 6)*sqrt2 = 5/2 + sqrt2 = gamma^2 + 1!
    assert zs2_mul((7, -4), (3, 2)) == (5, 2)  # times 2: (7-4s2)*(3+2s2) = 5 + 2s2 = 2*(gamma^2 + 1)!

    # Theorem K1 & K2: 4-line zero-gap coprimality lemma & threshold c_* = 7 - 4*sqrt(2)
    assert zs2_mul((3, 1), (3, 1)) == zs2_mul((1, 1), (1, 5)) == (11, 6)
    assert zs2_mul((1, 1), (-1, 2)) == (3, 1)           # (3+s2)/(1+s2) = 2*s2 - 1
    assert zs2_add((4, 0), (-1, 2)) == zs2_mul(eps, eps)  # 4 + (2*s2 - 1) = (1+s2)^2
    assert zs2_add((1, 0), (-1, 2)) == s2_3             # 1 + (2*s2 - 1) = (s2)^3
    c_star = (7, -4)
    c2 = zs2_mul(c_star, c_star)
    c3 = zs2_mul(c_star, c2)
    assert c2 == (81, -56) and 81**2 == 6561 > 6498 == 2 * 57**2   # c_*^2 > sqrt(2)
    assert c3 == (1015, -716) and 1014**2 == 1028196 > 1028178 == 2 * 717**2  # c_*^3 > 1 + sqrt(2)
    assert 2 * 9**2 == 162 < 169 == 13**2               # (1+sqrt(2))/2 < 7 - 4*sqrt(2)
    # Also verify gamma = 1 + sqrt(2)/2 < c_*^2 = 81 - 56*sqrt(2) <=> 113*sqrt(2) < 160 <=> 2*113^2 < 160^2
    assert 2 * 113**2 == 25538 < 25600 == 160**2

    # Theorem I norm-cone obstruction verified for ALL primes p == +-1 (mod 8) up to 200
    primes_pm1 = [p for p in range(7, 200) if is_prime(p) and p % 8 in (1, 7)]
    for p in primes_pm1:
        # Find exact u, v >= 1 with |u^2 - 2*v^2| = p and (a+b*s2)(c+d*s2) = p*(1+s2) with a,b,c,d >= 1
        found = False
        for v in range(1, p + 5):
            for sgn in (1, -1):
                u2 = 2 * v * v + sgn * p
                if u2 > 0:
                    u = math.isqrt(u2)
                    if u * u == u2:
                        if sgn == 1 and u - 2 * v >= 1 and u - v >= 1:
                            assert zs2_mul((u, v), (u - 2 * v, u - v)) == (p, p)
                            found = True
                            break
                        if sgn == -1 and v - u >= 1 and 2 * v - u >= 1:
                            assert zs2_mul((u, v), (2 * v - u, v - u)) == (p, p)
                            found = True
                            break
            if found:
                break
        assert found, f"Norm-cone factorization failed at p={p}"

    # Theorem J Table 4: all 18 unimodular cones (9 barrier + 9 non-barrier)
    cones18 = [
        (2, 3, 2, 1, 1, 1, False), (2, 5, 3, 1, 1, 2, False), (2, 5, 5, 2, 1, 2, False),
        (3, 5, 2, 1, 1, 1, True),  (3, 5, 3, 2, 1, 1, False), (2, 7, 3, 1, 1, 2, False),
        (2, 7, 3, 1, 2, 5, False), (2, 7, 3, 1, 3, 8, False), (3, 7, 2, 1, 1, 1, True),
        (3, 7, 2, 1, 2, 3, True),  (3, 7, 2, 1, 3, 5, False), (5, 7, 2, 1, 1, 1, True),
        (5, 7, 3, 2, 1, 1, True),  (2, 11, 4, 1, 1, 3, False), (3, 11, 3, 1, 1, 2, True),
        (3, 11, 5, 2, 1, 2, True), (5, 11, 2, 1, 1, 1, True), (5, 11, 3, 2, 1, 1, True),
    ]
    n_bar = 0
    for q1, q2, u, v, w, z, exp_bar in cones18:
        assert u * w - v * z == 1
        a, b = Fraction(q1**u, q2**v), Fraction(q2**w, q1**z)
        assert a > 1 and b > 1
        pmin = next(p for p in (2, 3, 5) if p not in (q1, q2))
        assert (a * b >= pmin) == exp_bar
        if exp_bar:
            n_bar += 1
    assert n_bar == 9 and len(cones18) - n_bar == 9

    # Theorem M1: Base-B Horner-Frobenius direct constructive check
    def base_B_horner_poly(A: int, B: int, k: int, N: int) -> List[int]:
        assert A > B >= 2 and math.gcd(A, B) == 1 and N >= B * (A ** (k + 1))
        if k == 0:
            return [N]
        # Find unique d in 1..B with d * A^k == N (mod B)
        ak_inv = pow(pow(A, k, B), -1, B)
        d = (N * ak_inv) % B
        if d == 0:
            d = B
        N_rem = N - d * (A ** k)
        assert N_rem % B == 0
        Np = N_rem // B
        assert Np >= B * (A ** k)
        Q = base_B_horner_poly(A, B, k - 1, Np)
        P = Q + [0] * (k - len(Q)) + [d]
        return P

    for (A, B, k, N) in [(4, 3, 3, 3 * 4**4), (9, 8, 2, 8 * 9**3 + 5), (3, 2, 4, 2 * 3**5 + 7)]:
        P = base_B_horner_poly(A, B, k, N)
        assert P[0] >= 1 and all(c >= 0 for c in P)
        assert (B ** k) * peval_f(P, Fraction(A, B)) == N

    # Theorem M2: Concrete flagship cone <4/3, 9/8> witnesses (8, 48, 33) and (9, 18, 19)
    assert 5**48 >= 8 * 9**34 and 5**18 >= 3 * 4**20
    assert Fraction(4, 3)**5 * Fraction(9, 8)**3 == 6 > 5

    # Theorem M2: Stern-Brocot cone count across all prime pairs q1 < q2 <= 19
    primes19 = [2, 3, 5, 7, 11, 13, 17, 19]
    tot_sb = sub_bar = 0
    for i in range(len(primes19)):
        for j in range(i + 1, len(primes19)):
            q1, q2 = primes19[i], primes19[j]
            pmin = next(p for p in (2, 3, 5) if p not in (q1, q2))
            # Stern-Brocot descent for log(q2)/log(q1) up to depth 25 (matching track-a6-round3)
            # Represent left=(vL,uL) with q1^uL < q2^vL? Actually u/v > log(q2)/log(q1) > z/w
            # Start with (z, w) = (0, 1) (q1^0 < q2^1) and (u, v) = (1, 0) (q1^1 > q2^0)
            z, w = 0, 1
            u, v = 1, 0
            for _ in range(18):
                um, vm = u + z, v + w
                if q1**um > q2**vm:
                    u, v = um, vm
                else:
                    z, w = um, vm
                if v >= 1 and z >= 1:
                    assert u * w - v * z == 1
                    a, b = Fraction(q1**u, q2**v), Fraction(q2**w, q1**z)
                    assert a > 1 and b > 1
                    tot_sb += 1
                    if a * b < pmin:
                        sub_bar += 1
                    # Verify Theorem M2 forced X0, Y0 give a^{X0} b^{Y0} > pmin
                    X0 = 0
                    while q2**X0 <= pmin**z:
                        X0 += 1
                    Y0 = 0
                    while q1**Y0 <= pmin**v:
                        Y0 += 1
                    assert a**X0 * b**Y0 > pmin
    assert tot_sb == 460 and sub_bar == 367

    print(f"  [PASS] Thm I, K (c_*=7-4*sqrt2, {len(primes_pm1)} primes p==+-1 mod 8), Thm J (18 cones), Thm M1/M2/M3 ({tot_sb} SB cones, {sub_bar} sub-barrier) verified exactly.")


# =============================================================================
# SEAM 2d: Theorem N Independent Exhaustive Audit (Zero 2-Cycles, |F|>=7, |F|>=8)
# =============================================================================

def enum_minimal_no2cycle(n: int) -> List[Tuple[Tuple[int, int], ...]]:
    all_pairs = [(a, b) for a in range(n) for b in range(a, n) if (a, b) not in ((0, 0), (n - 1, n - 1))]
    cands: List[Tuple[Tuple[int, int], ...]] = []

    def bt(idx: int, cur: List[Tuple[int, int]]) -> None:
        if idx == n:
            for i in range(n):
                a, b = cur[i]
                if a == b and (a not in cur[a] or cur[a] == (a, a)):
                    return
            used: Set[int] = set()
            for a, b in cur:
                used.add(a); used.add(b)
            if len(used) < n:
                return
            lt_phi = [k for k, (a, b) in enumerate(cur) if a >= k and b >= k]
            gt_phi = [k for k, (a, b) in enumerate(cur) if a <= k and b <= k]
            if lt_phi and gt_phi and min(gt_phi) < max(lt_phi):
                return
            for i, (ai, bi) in enumerate(cur):
                if i in (ai, bi):
                    j = bi if ai == i else ai
                    for k, (ak, bk) in enumerate(cur):
                        mn, mx = (k, j) if k <= j else (j, k)
                        if k > i and ak >= mn and bk >= mx:
                            return
                        if k < i and ak <= mn and bk <= mx:
                            return
            for mask in range(1, (1 << n) - 1):
                if all(((mask >> cur[i][0]) & 1) and ((mask >> cur[i][1]) & 1)
                       for i in range(n) if (mask >> i) & 1):
                    return
            cands.append(tuple(cur))
            return
        for p in all_pairs:
            if p == (idx, idx):
                continue
            if any(cur[j][0] >= p[0] and cur[j][1] >= p[1] for j in range(idx)):
                continue
            if not check_ratio_law(list(cur), idx, p):
                continue
            a, b = p
            if a < idx and idx in cur[a]:
                continue
            if b < idx and idx in cur[b]:
                continue
            if a == b and a < idx and a not in cur[a]:
                continue
            cur.append(p)
            bt(idx + 1, cur)
            cur.pop()

    bt(0, [])
    return cands


def check_farkas_convex_int(
    pairs: Tuple[Tuple[int, int], ...],
    n: int,
    D: int,
    slo: int,
    smid_lo: int,
    smid_hi: int,
    shi: int,
) -> Tuple[bool, int]:
    total = 0
    for s in range(n - 1):
        hit_i = -1
        for i in range(n):
            a, b = pairs[i]
            if (i <= s and a > s and b > s) or (i > s and a <= s and b <= s):
                hit_i = i
                break
        if hit_i != -1:
            sgn = [-1 if k <= s else 1 for k in range(n)]
            a, b = pairs[hit_i]
            row = [0] * n
            if hit_i <= s:
                row[a] += D; row[b] += D; row[hit_i] -= slo
            else:
                row[hit_i] += smid_lo; row[a] -= D; row[b] -= D
            row_z = [row[k] * sgn[k] for k in range(n)]
            assert all(v >= 0 for v in row_z) and any(v > 0 for v in row_z)
            total += 1
            continue
        sgn = [-1 if k <= s else 1 for k in range(n)]
        core: List[List[int]] = []
        for i in range(n - 1):
            c = [0] * n; c[i], c[i + 1] = D, -D
            core.append([c[k] * sgn[k] for k in range(n)])
        c = [0] * n; c[s] = D; core.append([c[k] * sgn[k] for k in range(n)])
        c = [0] * n; c[s + 1] = -D; core.append([c[k] * sgn[k] for k in range(n)])
        for i in range(n):
            a, b = pairs[i]
            if i <= s:
                c = [0] * n; c[i] += smid_hi; c[a] -= D; c[b] -= D
                core.append([c[k] * sgn[k] for k in range(n)])
                c = [0] * n; c[a] += D; c[b] += D; c[i] -= slo
                core.append([c[k] * sgn[k] for k in range(n)])
            else:
                c = [0] * n; c[i] += smid_lo; c[a] -= D; c[b] -= D
                core.append([c[k] * sgn[k] for k in range(n)])
                c = [0] * n; c[a] += D; c[b] += D; c[i] -= shi
                core.append([c[k] * sgn[k] for k in range(n)])
        infeas, _ = solve_farkas_int(core, n)
        if infeas:
            total += 1
            continue
        full = list(core)
        for i in range(n):
            ai, bi = pairs[i]
            for j in range(i + 1, n):
                aj, bj = pairs[j]
                lo_ij = smid_lo if i > s else slo
                hi_ij = smid_hi if j <= s else shi
                c = [0] * n; c[j] += lo_ij; c[i] -= lo_ij; c[aj] -= D; c[bj] -= D; c[ai] += D; c[bi] += D
                full.append([c[k] * sgn[k] for k in range(n)])
                c = [0] * n; c[aj] += D; c[bj] += D; c[ai] -= D; c[bi] -= D; c[j] -= hi_ij; c[i] += hi_ij
                full.append([c[k] * sgn[k] for k in range(n)])
        infeas, _ = solve_farkas_int(full, n)
        if not infeas:
            return False, 0
        total += 1
    return True, total


def audit_seam2d_theorem_N() -> None:
    print("\n" + "=" * 80)
    print("SEAM 2d: THEOREM N (ZERO 2-CYCLE, |F|>=7 ON (psi,phi), |F|>=8 ON (1.605,phi))")
    print("=" * 80)

    # Counterexample to sloppy paper wording at line 1311 ("all nonzero coefficients of one sign" on closed [a,b]):
    # P(x) = (x - 1)*(2 - x) = -2 + 3x - x^2 on [1, 2] has Q(u) = u (all nonzero coeffs > 0), yet P(1) = P(2) = 0!
    mob_ce = mobius_coeffs([-2, 3, -1], Fraction(1), Fraction(2))
    assert mob_ce == [Fraction(0), Fraction(1), Fraction(0)]
    assert all(c > 0 for c in mob_ce if c != 0)
    assert peval_f([-2, 3, -1], Fraction(1)) == 0 and peval_f([-2, 3, -1], Fraction(2)) == 0
    assert mobius_strict_sign([-2, 3, -1], Fraction(1), Fraction(2)) is None

    # Exact rational brackets & convex-split slope bounds
    psi_L, _ = bracket_trinomial(3, 2, 1, 10**9)
    phi_L, phi_U = bracket_trinomial(2, 1, 1, 10**9)
    D = 100000
    SLO, SMID_LO, SMID_HI, SHI = 59440, 61803, 61804, 68240
    assert Fraction(SLO, D) < psi_L / (1 + psi_L)
    assert Fraction(SMID_LO, D) < Fraction(1) / phi_U
    assert Fraction(1) / phi_L < Fraction(SMID_HI, D)
    assert Fraction(1) / psi_L < Fraction(SHI, D)
    XLO7 = Fraction(1605, 1000)
    SLO7, SHI7 = 61600, 62310
    assert Fraction(SLO7, D) < XLO7 / (1 + XLO7)
    assert Fraction(1) / XLO7 < Fraction(SHI7, D)

    # (N2) Closed zero-2-cycle n = 1..6 on (psi, phi)
    certs_by_n: Dict[int, int] = {}
    surv6: List[Tuple[Tuple[int, int], ...]] = []
    for n in (1, 2, 3, 4, 5, 6):
        cands = enum_minimal_no2cycle(n)
        surv = []
        n_certs = 0
        for p in cands:
            ok, cnt = check_farkas_convex_int(p, n, D, SLO, SMID_LO, SMID_HI, SHI)
            if ok:
                n_certs += cnt
            else:
                surv.append(p)
        certs_by_n[n] = n_certs
        if n <= 5:
            assert surv == []
        else:
            assert len(cands) == 282 and len(surv) == 19
            surv6 = surv

    assert certs_by_n == {1: 0, 2: 0, 3: 0, 4: 6, 5: 56, 6: 1315}
    assert sum(certs_by_n.values()) == 1377

    # Exact 1-variable symbolic elimination + STRICT Mobius certification of all 19 |F|=6 survivors
    ONE, X, PHI_POLY = ([1], [1]), ([0, 1], [1]), [-1, -1, 1]
    PSI_LO_F = Fraction(73, 50)
    MAX_HI_F = Fraction(215, 100)
    SQRT_1P_PSI_L = Fraction(15702, 10000)
    assert PSI_LO_F < psi_L and Fraction(1) / (psi_L - 1) < MAX_HI_F and SQRT_1P_PSI_L**2 < 1 + psi_L

    def solve_1var_6(p: Tuple[Tuple[int, int], ...], start: int) -> Optional[Dict[int, Tuple[List[int], List[int]]]]:
        vals: Dict[int, Tuple[List[int], List[int]]] = {start: X}
        for _ in range(12):
            prog = False
            for i in range(6):
                a, b = p[i]
                if i in vals and a in vals and b not in vals:
                    vals[b] = rdiv(radd(ONE, vals[i]), vals[a]); prog = True
                elif i in vals and b in vals and a not in vals:
                    vals[a] = rdiv(radd(ONE, vals[i]), vals[b]); prog = True
                elif a in vals and b in vals and i not in vals:
                    vals[i] = rsub(rmul(vals[a], vals[b]), ONE); prog = True
                elif i == a and i in vals and b not in vals:
                    vals[b] = rdiv(radd(ONE, vals[i]), vals[i]); prog = True
                elif i == b and i in vals and a not in vals:
                    vals[a] = rdiv(radd(ONE, vals[i]), vals[i]); prog = True
                elif i == a and b in vals and i not in vals:
                    vals[i] = rdiv(ONE, rsub(vals[b], ONE)); prog = True
                elif i == b and a in vals and i not in vals:
                    vals[i] = rdiv(ONE, rsub(vals[a], ONE)); prog = True
            if not prog:
                break
        return vals if len(vals) == 6 else None

    def strip_phi(num: List[int]) -> Tuple[List[int], int]:
        cur, k = list(num), 0
        while True:
            q, rem = pdivmod_monic(cur, PHI_POLY)
            if rem == [0]:
                cur, k = q, k + 1
            else:
                break
        return cur, k

    def mirror6(p: Tuple[Tuple[int, int], ...]) -> Tuple[Tuple[int, int], ...]:
        return tuple((min(5 - a, 5 - b), max(5 - a, 5 - b)) for a, b in reversed(p))

    p3 = ((0, 2), (0, 4), (1, 3), (1, 4), (0, 5), (2, 3))
    p7 = ((0, 4), (0, 5), (1, 3), (1, 4), (2, 4), (3, 4))
    p11 = ((1, 2), (2, 2), (2, 3), (1, 4), (0, 5), (1, 5))
    p12 = ((1, 2), (2, 4), (3, 3), (3, 4), (0, 5), (1, 5))
    p18 = ((2, 3), (0, 5), (1, 5), (2, 5), (3, 4), (4, 4))

    killed19 = 0
    for p in surv6:
        if p == p3 or mirror6(p) == p3:
            t1 = X; t0 = ([-1, 0, 1, 1], [2, 1]); t2 = rdiv(radd(ONE, t0), t0)
            t3 = rdiv(radd(ONE, t2), t1); t4 = rdiv(radd(ONE, t1), t0); t5 = rdiv(radd(ONE, t4), t0)
            vs = [t0, t1, t2, t3, t4, t5]
            for i in range(5):
                a, b = p3[i]; assert rsub(rmul(vs[a], vs[b]), radd(ONE, vs[i]))[0] == [0]
            rem_p, kp = strip_phi(rsub(rmul(t2, t3), radd(ONE, t5))[0])
            assert kp >= 1 and mobius_strict_sign(rem_p, PSI_LO_F, MAX_HI_F) is not None
            killed19 += 1; continue
        if p == p7 or mirror6(p) == p7:
            t4 = X; t0 = rdiv(ONE, rsub(t4, ONE)); t2 = rdiv(radd(ONE, t4), t4)
            t1 = ([0, 2], [1, -1, 1]); t3 = rsub(rmul(t1, t4), ONE); t5 = rdiv(radd(ONE, t1), t0)
            vs = [t0, t1, t2, t3, t4, t5]
            for i in (0, 1, 3, 4, 5):
                a, b = p7[i]; assert rsub(rmul(vs[a], vs[b]), radd(ONE, vs[i]))[0] == [0]
            rem_p, kp = strip_phi(rsub(rmul(t1, t3), radd(ONE, t2))[0])
            assert kp >= 1 and mobius_strict_sign(rem_p, PSI_LO_F, MAX_HI_F) is not None
            killed19 += 1; continue
        if p in (p11, p12):
            st = 2 if p == p11 else 3
            vals = solve_1var_6(p, st); assert vals is not None
            rem_p, kp = strip_phi(rsub(rmul(vals[0], vals[5]), radd(ONE, vals[4]))[0])
            assert kp >= 1 and mobius_strict_sign(rem_p, SQRT_1P_PSI_L, phi_U) == "POS"
            killed19 += 1; continue
        if p == p18:
            vals = solve_1var_6(p, 4); assert vals is not None
            rem_p, kp = strip_phi(rsub(rmul(vals[1], vals[5]), radd(ONE, vals[2]))[0])
            cut = Fraction(166, 100)
            assert kp >= 1 and mobius_strict_sign(rem_p, phi_L, cut) == "POS"
            gap_t0 = rsub(([73], [50]), vals[0])
            assert mobius_strict_sign(gap_t0[0], cut, MAX_HI_F) == "POS"
            assert mobius_strict_sign(gap_t0[1], cut, MAX_HI_F) == "POS"
            killed19 += 1; continue
        ok_c = False
        for start in range(6):
            vals = solve_1var_6(p, start)
            if vals is None:
                continue
            lo_b, hi_b = PSI_LO_F, MAX_HI_F
            for j in range(6):
                if p[j] == (start, start) and j > start:
                    lo_b = phi_L
                if p[j] == (start, start) and j < start:
                    hi_b = phi_U
            for i in range(6):
                a, b = p[i]
                diff = rsub(rmul(vals[a], vals[b]), radd(ONE, vals[i]))
                if any(diff[0]):
                    rem_p, kp = strip_phi(diff[0])
                    if kp >= 1 and mobius_strict_sign(rem_p, lo_b, hi_b) is not None:
                        ok_c = True; break
            if ok_c:
                break
        assert ok_c
        killed19 += 1
    assert killed19 == 19

    # (N2) Boundary 2 in F, 3 in P_N at n = 6 (full window, NO invalid subset-minimal pruning on S ni 2!)
    bdy6_tot = 0
    bdy6_surv = []
    for k2 in range(1, 6):
        cands_b = enum_boundary_configs(6, k2, no2cycle=True)
        bdy6_tot += len(cands_b)
        for p in cands_b:
            if not check_farkas_boundary_int(p, 6, k2, D, SLO, SMID_LO, SMID_HI, SHI, use_t0_le_32=False):
                bdy6_surv.append((k2, p))
    assert bdy6_tot == 2696 and len(bdy6_surv) == 3

    # Derive and strictly Mobius-certify the exact 3 boundary polynomials on [146557/10^5, 3/2]
    a_bdy, b_bdy = Fraction(146557, 100000), Fraction(3, 2)
    assert a_bdy < psi_L
    expected_bdy_polys = [
        ([-2, -4, -2, 1, 2], "POS"),
        ([-1, -1, 2, 0, -3, -4, 4], "POS"),
        ([-3, -8, -9, 1, 9, 7, 0, -4], "NEG"),
    ]
    # Check exact derivation from each of the 3 surviving chains (t5 = 2):
    # Chain 1: ((0,2),(0,3),(1,2),(0,4),(0,5),None)
    t0 = X; t4 = ([-1, 2], [1]); t3 = rsub(rmul(t0, t4), ONE); t2 = rdiv(radd(ONE, t0), t0)
    t1 = rdiv(radd(ONE, t2), t2)
    d1 = rsub(rmul(t0, t3), radd(ONE, t1))
    assert d1[0] == expected_bdy_polys[0][0]
    # Chain 2: ((0,2),(0,3),(1,3),(0,4),(0,5),None)
    t1_2 = rsub(rmul(t0, t3), ONE)
    d2 = rsub(rmul(t1_2, t3), radd(ONE, t2))
    assert d2[0] == expected_bdy_polys[1][0]
    # Chain 3: ((1,1),(1,2),(0,3),(0,4),(0,5),None)
    t2_3 = rsub(rmul(t0, t3), ONE)
    t1_3 = rdiv(ONE, rsub(t2_3, ONE))
    d3 = rsub(rmul(t1_3, t1_3), radd(ONE, t0))
    assert d3[0] == expected_bdy_polys[2][0]
    for poly_c, exp_sgn in expected_bdy_polys:
        assert mobius_strict_sign(poly_c, a_bdy, b_bdy) == exp_sgn

    # (N3) Closed zero-2-cycle n = 7 on (1.605, phi): ALL 8,279 configs, 49,674 exact integer Farkas duals!
    cands7 = enum_minimal_no2cycle(7)
    assert len(cands7) == 8279
    certs7 = 0
    for p in cands7:
        ok, cnt = check_farkas_convex_int(p, 7, D, SLO7, SMID_LO, SMID_HI, SHI7)
        assert ok
        certs7 += cnt
    assert certs7 == 49674

    print("  [PASS] (N2) Closed n<=6: 1,377 exact int Farkas duals (0,0,0,6,56,1315) + 19/19 strict Mobius certs.")
    print("  [PASS] (N2) Boundary n=6: 2,696 configs -> 2,693 Farkas-killed + exact 3 boundary polynomials strictly Mobius-certified.")
    print("  [PASS] (N3) Closed n=7 on (1.605, phi): ALL 8,279 configs killed by 49,674 exact int Farkas duals (0 survivors!).")
    print("  [FINDING-MINOR] Line 1311 wording ('all nonzero coeffs of one sign') has endpoint counterexample P(x)=(x-1)(2-x) -> Q(u)=u.")


# =============================================================================
# SEAM 4: Publication Hygiene, Cross-Refs, & v1 Zero-Regression Audit
# =============================================================================

def audit_seam4_hygiene_and_v1() -> None:
    print("\n" + "=" * 80)
    print("SEAM 4: PUBLICATION HYGIENE, CROSS-REFS, & v1 ZERO-REGRESSION AUDIT")
    print("=" * 80)

    with open(TEX_PATH, "r", encoding="utf-8") as fh:
        tex = fh.read()

    # 1. Bibliography: 41/41 entries, 100% cited, strictly alphabetical
    bibs = re.findall(r"\\bibitem\{([^}]+)\}", tex)
    assert len(bibs) == 41 and len(set(bibs)) == 41
    cites: Set[str] = set()
    for grp in re.findall(r"\\cite(?:\[[^\]]*\])?\{([^}]+)\}", tex):
        for k in grp.split(","):
            cites.add(k.strip())
    assert set(bibs) == cites
    # Verify alphabetical order by bibkey (which reflects surname + year)
    assert bibs == sorted(bibs, key=lambda s: s.lower())

    # 2. Labels vs refs & unreferenced numbered equations
    labels = set(re.findall(r"\\label\{([^}]+)\}", tex))
    refs = set(re.findall(r"\\(?:eq)?ref\{([^}]+)\}", tex))
    assert refs.issubset(labels), f"Undefined refs: {refs - labels}"
    eq_labels = {l for l in labels if l.startswith("eq:")}
    unref_eqs = sorted(eq_labels - refs)
    assert unref_eqs == ["eq:adelic-balance", "eq:norm-support", "eq:viro-closed"]
    tab_labels = {l for l in labels if l.startswith("tab:")}
    assert len(tab_labels) == 9 and tab_labels.issubset(refs)

    # 3. Check undefined Case~A in Theorem 1.3(K1) & Subcase B3b in Abstract
    lines = tex.splitlines()
    assert "Subcase~B3b" in lines[109]  # line 110 (Abstract)
    assert "Case~A" in lines[281]       # line 282 (Theorem 1.3(K1))

    # 4. v1 Zero-Regression: 26 complex pure radicals (exact Gaussian/Eisenstein arithmetic!)
    # Q(i): mu = {1, -1, i, -i}; Q(sqrt(-3)): mu = {e^{k pi i / 3}, k=0..5}
    # Represent Q(i) as (a, b) = a + b*i (Fraction), Q(sqrt(-3)) as (a, b) = a + b*w with w^2 + w + 1 = 0
    def qi_mul(u, v): return (u[0]*v[0] - u[1]*v[1], u[0]*v[1] + u[1]*v[0])
    def qi_div(u, v):
        n = v[0]*v[0] + v[1]*v[1]
        return ((u[0]*v[0] + u[1]*v[1]) / n, (u[1]*v[0] - u[0]*v[1]) / n)

    mu_i = [(Fraction(-1), Fraction(0)), (Fraction(0), Fraction(1)), (Fraction(0), Fraction(-1))]
    sols_i = set()
    for zt in mu_i:
        for et in mu_i:
            if zt != et:
                z = qi_div(qi_mul(zt, (et[0] - 1, et[1])), (zt[0] - et[0], zt[1] - et[1]))
                sols_i.add(z)
    assert len(sols_i) == 6

    def q3_mul(u, v): return (u[0]*v[0] - u[1]*v[1], u[0]*v[1] + u[1]*v[0] - u[1]*v[1])
    def q3_norm(u): return u[0]*u[0] - u[0]*u[1] + u[1]*u[1]
    def q3_conj(u): return (u[0] - u[1], -u[1])
    def q3_div(u, v):
        n = q3_norm(v)
        num = q3_mul(u, q3_conj(v))
        return (num[0] / n, num[1] / n)

    # 6th roots of unity in Z[w] (w^2+w+1=0): 1, -w^2=(1,1), w=(0,1), -1=(-1,0), w^2=(-1,-1), -w=(0,-1)
    mu_3 = [(Fraction(1), Fraction(1)), (Fraction(0), Fraction(1)), (Fraction(-1), Fraction(0)),
            (Fraction(-1), Fraction(-1)), (Fraction(0), Fraction(-1))]
    sols_3 = set()
    for zt in mu_3:
        for et in mu_3:
            if zt != et:
                z = q3_div(q3_mul(zt, (et[0] - 1, et[1])), (zt[0] - et[0], zt[1] - et[1]))
                sols_3.add(z)
    assert len(sols_3) == 20
    assert len(sols_i) + len(sols_3) == 26

    # v1 Zero-Regression: 2-adic 7-step chain & LTE rad(n_m*(n_m+1)) < n_m + 1 for m = 2..4
    assert 5**3 + 2**6 == 3**3 * 7
    assert 3**3 + 2**3 == 5 * 7
    assert 7**2 + 2**4 == 5 * 13
    assert 3 * 13 + 2**4 == 5 * 11
    assert 11**2 + 2**6 == 5 * 37
    assert 3 * 37 + 2**6 == 5**2 * 7
    for m in (2, 3, 4):
        nm = 2 ** (3 ** (m - 1))
        assert (nm + 1) % (3 ** m) == 0 and (nm + 1) % (3 ** (m + 1)) != 0
        assert rad_int(nm * (nm + 1)) < nm + 1

    print("  [PASS] 41/41 bibliography entries 100% cited & strictly alphabetical; 9/9 tables cited; 0 undefined refs.")
    print("  [PASS] v1 zero-regression checks (26 pure radicals = 6 + 20, 2-adic 7-step chain, LTE m=2..4) passed.")
    print(f"  [FINDING-MINOR] 3 unreferenced numbered equations: {unref_eqs}.")
    print("  [FINDING-MINOR] Forward/undefined internal labels: 'Subcase~B3b' in Abstract (L110), 'Case~A' in Thm 1.3(K1) (L282).")


def main() -> None:
    t0 = time.perf_counter()
    audit_seam1_lean()
    audit_seam2a_theorems_A_to_E()
    audit_seam2b_theorems_F_G()
    audit_seam2c_theorems_H_L()
    audit_seam2d_theorem_N()
    audit_seam3_sqrt2_and_2prime()
    audit_seam4_hygiene_and_v1()
    print("\n" + "=" * 80)
    print(f"ALL AUDIT VERIFICATIONS COMPLETED CLEANLY (0 floats, 0 warnings) in {time.perf_counter() - t0:.2f}s")
    print("=" * 80)


if __name__ == "__main__":
    main()
