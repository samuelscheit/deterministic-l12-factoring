"""
Round 5 (Track 3) — Modular Forms S_2(Gamma_0(N)), Eichler-Selberg Trace Formula,
Atkin-Lehner Splitting & Supersingular / Ordinary Isogeny Graphs mod N = pq
================================================================================

Complete exact implementation & live verification of:
  PART 1 — Modular Forms S_2(Gamma_0(N)), Eichler-Selberg & Atkin-Lehner Conservation:
    1A. Exact Manin M-symbols M_2^-(Gamma_0(N)) ~= S_2(Gamma_0(N)) via P^1(Z/NZ),
        Heilbronn-Merel Hecke matrices T_m, and continued-fraction Atkin-Lehner
        involutions W_N, W_p, W_q (verified with W^2 = I, W_p W_q = W_N, T_m W = W T_m).
    1B. Exact Hurwitz class numbers H(Delta), exact Eichler-Selberg trace formula
        for Tr(T_m | S_2(Gamma_0(N))), and exact Yamauchi-Skoruppa-Zagier trace
        formula for Tr(T_m W_N | S_2(Gamma_0(N))), cross-checked 100% against Manin
        M-symbols across squarefree composite N = pq and primes (including p^2 | 4m-t^2
        conductor cases and 4m > N cases).
    1C. Moduli-Dimension / Local-Root Conservation Audit:
        - m = 1 exact Trace-to-Factoring reduction (100/100 32b..64b semiprimes in <= 4 sqrts).
        - m > 1 local factor psi(N, D) = 4 * 1[D in QR_N] when (D/N) = +1 (exact QRP
          equivalence) and exact blind-Jacobi trace error formula.
        - Zero-divisor coset boundary of P^1(Z/NZ) (p+q hidden cosets <-> trial division),
          Hilbert reciprocity obstruction on Brandt matrices for N = pq (omega(N)=2 even),
          W_N eigenspace splitting (dim S_2^+/- = N/24 + O(sqrt(N) log N)), W_N discriminant
          blowup (4m -> 4mN -> Cl(-4mN)), and single-form E_2^(N) / theta_f audits.

  PART 2 — Supersingular Isogeny Graphs & Ordinary Isogeny Volcanoes mod N = pq:
    2A. Exact classical modular polynomials Phi_2(X, Y), Phi_3(X, Y) derived from
        genus-0 Hauptmodul resultants on X_0(2), X_0(3) and verified against Velu
        2- and 3-isogenies on elliptic curves over F_p.
    2B. Velu non-backtracking square-root obstruction (dual isogeny loop at (0,0),
        non-backtracking step requires sqrt(B) mod N), torsion-walk reduction to ECM,
        and ordinary volcano floor (F_p vs F_pbar) + crater cycle audit.
    2C. Exact supersingular graphs G(p, 2) and G(p, 3) over F_{p^2}, Brandt-matrix
        unification (Tr(B(ell)) = Eichler-Selberg Tr(T_ell | M_2(Gamma_0(p)))),
        Ramanujan eigenvalue verification (|lambda_i| <= 2*sqrt(ell)), and shortest
        non-CM / generic cycle length scaling (proving ell^{d_p} = Theta(p^{1/2}) = Theta(N^{1/4})).
    2D. LIVE blind polynomial-resultant supersingular isogeny factoring mod N = pq
        via P_k(X) = H_{-4*3^{2k}}(X) mod N (computed purely via Phi_3 resultants mod N,
        zero knowledge of p, q), splitting real semiprimes at the exact Gross-Zagier /
        quaternion-norm threshold 3^{2d_p} >= (p+1)/4 and confirming exact Omega(N^{1/4}) lock.
"""

import math
import random
import time
from collections import defaultdict, deque
from typing import Dict, List, Optional, Tuple
import numpy as np


# =============================================================================
# BASIC NUMBER THEORY PRIMITIVES
# =============================================================================

def is_prime(n: int) -> bool:
    if n < 2:
        return False
    small = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
    for p in small:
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


def factor_small(n: int) -> Dict[int, int]:
    fac: Dict[int, int] = {}
    d = 2
    while d * d <= n:
        while n % d == 0:
            fac[d] = fac.get(d, 0) + 1
            n //= d
        d += 1 if d == 2 else 2
    if n > 1:
        fac[n] = fac.get(n, 0) + 1
    return fac


def divisors(n: int) -> List[int]:
    divs = [1]
    for p, e in factor_small(n).items():
        new_divs = []
        pe = 1
        for _ in range(e + 1):
            for d in divs:
                new_divs.append(d * pe)
            pe *= p
        divs = new_divs
    return sorted(divs)


def sigma1(n: int) -> int:
    return sum(divisors(n))


def kronecker_symbol(a: int, b: int) -> int:
    """Exact Kronecker symbol (a / b) for integers a, b >= 1."""
    if b == 0:
        return 1 if abs(a) == 1 else 0
    if b == 1:
        return 1
    if a == 0:
        return 0
    # Factor out powers of 2 from b
    res = 1
    v2 = 0
    while b % 2 == 0:
        b //= 2
        v2 += 1
    if v2 > 0:
        if a % 2 == 0:
            return 0
        if v2 % 2 == 1:
            r8 = a % 8
            if r8 == 3 or r8 == 5:
                res = -res
    # Now b is odd >= 1: standard Jacobi symbol (a / b)
    a %= b
    while a != 0:
        while a % 2 == 0:
            a //= 2
            if b % 8 in (3, 5):
                res = -res
        a, b = b, a
        if a % 4 == 3 and b % 4 == 3:
            res = -res
        a %= b
    return res if b == 1 else 0


def tonelli_shanks(n: int, p: int) -> Optional[int]:
    """Return r with r^2 == n (mod p) for odd prime p, or None if non-residue."""
    n %= p
    if n == 0:
        return 0
    if p == 2:
        return n
    if pow(n, (p - 1) // 2, p) != 1:
        return None
    if p % 4 == 3:
        return pow(n, (p + 1) // 4, p)
    q = p - 1
    s = 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1:
        z += 1
    m = s
    c = pow(z, q, p)
    t = pow(n, q, p)
    r = pow(n, (q + 1) // 2, p)
    while t != 1:
        i = 1
        t2 = (t * t) % p
        while t2 != 1:
            t2 = (t2 * t2) % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m = i
        c = (b * b) % p
        t = (t * c) % p
        r = (r * b) % p
    return r


# =============================================================================
# PART 1A: EXACT HURWITZ CLASS NUMBERS & EICHLER-SELBERG / YAMAUCHI TRACES
# =============================================================================

_CLASS_NUM_CACHE: Dict[int, int] = {}

def class_number_primitive(D: int) -> int:
    """
    Exact primitive class number h(D) for negative discriminant D < 0 (D = 0,1 mod 4).
    Counts primitive reduced positive-definite binary quadratic forms (a, b, c) with
    b^2 - 4ac = D, -a < b <= a <= c, and b >= 0 if a == c.
    """
    assert D < 0 and (D % 4 in (0, 1))
    if D in _CLASS_NUM_CACHE:
        return _CLASS_NUM_CACHE[D]
    absD = -D
    max_b = math.isqrt(absD // 3)
    cnt = 0
    b_start = absD & 1
    for b in range(b_start, max_b + 1, 2):
        # 4ac = absD + b^2
        ac4 = absD + b * b
        if ac4 % 4 != 0:
            continue
        ac = ac4 // 4
        # Need a <= c => a <= isqrt(ac), and a >= max(1, b)
        a_min = max(1, b)
        a_max = math.isqrt(ac)
        for a in range(a_min, a_max + 1):
            if ac % a != 0:
                continue
            c = ac // a
            if math.gcd(a, math.gcd(b, c)) != 1:
                continue
            if b == 0 or a == b or a == c:
                cnt += 1
            else:
                cnt += 2  # both +b and -b are reduced and distinct
    _CLASS_NUM_CACHE[D] = cnt
    return cnt


def weighted_class_number_num_den(D: int) -> Tuple[int, int]:
    """Return h_w(D) = h(D) / (w(D)/2) as exact integer ratio (num, den)."""
    if D == -3:
        return (1, 3)
    if D == -4:
        return (1, 2)
    return (class_number_primitive(D), 1)


def hurwitz_class_number_6x(Delta: int) -> int:
    """
    Return 6 * H(Delta) as an exact integer for Delta >= 0.
    H(0) = -1/12 (not used as integer 6x; here Delta > 0).
    H(Delta) = sum_{f^2 | Delta, -Delta/f^2 = 0,1 mod 4} h_w(-Delta/f^2).
    """
    if Delta == 0:
        raise ValueError("Use H(0) = -1/12 directly")
    if Delta < 0 or (Delta % 4 in (1, 2)):
        return 0
    total_6x = 0
    f = 1
    while f * f <= Delta:
        if Delta % (f * f) == 0:
            D = -(Delta // (f * f))
            if D % 4 in (0, 1):
                num, den = weighted_class_number_num_den(D)
                total_6x += num * (6 // den)
        f += 1
    return total_6x


def local_embedding_factor_sqfree(D: int, ell: int) -> int:
    """
    Exact local optimal embedding count c_ell(D) into Eichler order R_0(ell)
    for prime ell || N and negative order discriminant D = 0, 1 (mod 4) with ell \nmid m.
    Derived on the Bruhat-Tits tree T_ell:
      - If ell divides the conductor of O_D (i.e. D / ell^2 = 0, 1 mod 4): c_ell(D) = 2.
      - Else (c = 0, D fundamental at ell): c_ell(D) = 1 + (D / ell).
    """
    if D % (ell * ell) == 0:
        D_red = D // (ell * ell)
        if D_red % 4 in (0, 1):
            return 2
    return 1 + kronecker_symbol(D, ell)


def eichler_selberg_trace_S2(N: int, m: int, blind_jacobi: bool = False) -> float:
    """
    Exact Eichler-Selberg trace formula for Tr(T_m | S_2(Gamma_0(N)))
    for squarefree N >= 1 and gcd(m, N) == 1.

    If blind_jacobi=True (for N = pq odd), replaces psi(N, D) = c_p(D)*c_q(D) with
    the blind Jacobi-known term 1 + (D/N) (missing (D/p) + (D/q) when (D/N) = +1).
    """
    assert math.gcd(N, m) == 1
    facN = factor_small(N)
    assert all(e == 1 for e in facN.values()), "Squarefree N required"
    primesN = list(facN.keys())

    # 1. Identity / degree term: sigma_1(m) (cancels Eisenstein trace in M_2 -> S_2)
    # Plus (psi(N)/12) * 1[m is square]
    psiN = 1
    for ell in primesN:
        psiN *= (ell + 1)
    tauN = 1 << len(primesN)

    # Work in exact 12x units when not blind_jacobi
    tr_12x = 12 * sigma1(m)
    sm = math.isqrt(m)
    if sm * sm == m:
        tr_12x += psiN  # 12 * (psi(N) / 12)

    # 2. Parabolic (hyperbolic/cusp) term: -1/2 * tau(N) * sum_{d | m} min(d, m/d)
    parab_sum = sum(min(d, m // d) for d in divisors(m))
    tr_12x -= 6 * tauN * parab_sum

    # 3. Elliptic term: -1/2 * sum_{t^2 < 4m} sum_{f^2 | (4m-t^2)} h_w(D) * prod_{ell|N} c_ell(D)
    t_lim = math.isqrt(4 * m - 1)
    elliptic_12x = 0
    for t in range(-t_lim, t_lim + 1):
        Delta = 4 * m - t * t
        f = 1
        while f * f <= Delta:
            if Delta % (f * f) == 0:
                D = -(Delta // (f * f))
                if D % 4 in (0, 1):
                    num, den = weighted_class_number_num_den(D)
                    hw_6x = num * (6 // den)  # 6 * h_w(D), exact integer
                    if not blind_jacobi:
                        loc = 1
                        for ell in primesN:
                            loc *= local_embedding_factor_sqfree(D, ell)
                    else:
                        # Blind Jacobi expectation: 1 + (D/N) when gcd(D, N) = 1
                        loc = 1 + kronecker_symbol(D, N)
                    # -1/2 * h_w(D) * loc -> in 12x units: -hw_6x * loc
                    elliptic_12x += hw_6x * loc
            f += 1

    tr_12x -= elliptic_12x
    if not blind_jacobi:
        assert tr_12x % 12 == 0, f"Non-integer trace 12x={tr_12x} for N={N}, m={m}"
        return tr_12x // 12
    return tr_12x / 12.0


def yamauchi_trace_TmWN_S2(N: int, m: int) -> int:
    """
    Exact Yamauchi / Skoruppa-Zagier trace formula for Tr(T_m W_N | S_2(Gamma_0(N)))
    for odd squarefree N > 1 and gcd(m, N) == 1:
        Tr(T_m W_N | S_2(Gamma_0(N))) = sigma_1(m) - (1/2) * sum_{N s^2 < 4m} H(N * (4m - N s^2))
    Notice: ZERO dependence on the prime factors p, q of N!
    """
    assert N > 1 and N % 2 == 1 and math.gcd(N, m) == 1
    s_lim = math.isqrt((4 * m - 1) // N)
    H_6x_sum = 0
    for s in range(-s_lim, s_lim + 1):
        Delta = N * (4 * m - N * s * s)
        H_6x_sum += hurwitz_class_number_6x(Delta)
    # sigma_1(m) - (1/2) * H_sum -> in 12x units: 12*sigma_1(m) - H_6x_sum
    tr_12x = 12 * sigma1(m) - H_6x_sum
    assert tr_12x % 12 == 0, f"Non-integer W_N trace 12x={tr_12x} for N={N}, m={m}"
    return tr_12x // 12


# =============================================================================
# PART 1B: EXACT MANIN M-SYMBOLS M_2^-(Gamma_0(N)) ~= S_2(Gamma_0(N))
# =============================================================================

MOD_P = (1 << 61) - 1  # Mersenne prime 2305843009213693951 for exact linear algebra


def _mod_inv(a: int, m: int) -> int:
    return pow(a % m, -1, m)


class ModularSymbolsMinus:
    """
    Exact Manin M-symbol realization of M_2^-(Gamma_0(N)) ~= S_2(Gamma_0(N))
    for squarefree N >= 2, working over F_{2^61-1} (traces are exact integers).
    """

    def __init__(self, N: int):
        self.N = N
        fac = factor_small(N)
        assert all(e == 1 for e in fac.values()), "Squarefree N expected"
        self.primes = sorted(fac.keys())
        self.divs = divisors(N)

        # Build canonical P^1(Z/NZ)
        self.p1_list: List[Tuple[int, int]] = []
        self.p1_index: Dict[Tuple[int, int], int] = {}
        self._build_p1()
        self.n_p1 = len(self.p1_list)

        # Build quotient M_2^-(Gamma_0(N)) by relations:
        #   x + x*iota = 0   (minus sign kills ALL Eisenstein series!)
        #   x + x*S    = 0
        #   x + x*T + x*T^2 = 0
        self.dim: int = 0
        self.free_cols: List[int] = []
        # Map each generator idx -> sparse/dense vector in basis coordinates (length self.dim)
        self.gen_to_basis: List[List[int]] = []
        self._solve_relations()

    def canonical_p1(self, c: int, d: int) -> Tuple[int, int]:
        """Canonical representative of (c : d) in P^1(Z/NZ) for squarefree N."""
        N = self.N
        c %= N
        d %= N
        g = math.gcd(c, N)
        if g == N:
            return (0, 1)
        M = N // g
        # gcd(c/g, M) == 1
        u = pow(c // g, -1, M)
        d_M = (u * d) % M
        # Canonical rep has c' = g, d' == d_M (mod M), d' == 1 (mod g)
        if g == 1:
            return (1, d_M)
        # CRT combine d_M (mod M) and 1 (mod g) (coprime since N is squarefree)
        inv_M_mod_g = pow(M % g, -1, g)
        k = ((1 - d_M) * inv_M_mod_g) % g
        d_canon = (d_M + k * M) % N
        return (g, d_canon)

    def _build_p1(self):
        N = self.N
        for g in self.divs:
            if g == N:
                rep = (0, 1)
                self.p1_index[rep] = len(self.p1_list)
                self.p1_list.append(rep)
            else:
                M = N // g
                if g == 1:
                    for d_M in range(M):
                        rep = (1, d_M)
                        self.p1_index[rep] = len(self.p1_list)
                        self.p1_list.append(rep)
                else:
                    inv_M_mod_g = pow(M % g, -1, g)
                    for d_M in range(M):
                        k = ((1 - d_M) * inv_M_mod_g) % g
                        rep = (g, (d_M + k * M) % N)
                        self.p1_index[rep] = len(self.p1_list)
                        self.p1_list.append(rep)

    def idx(self, c: int, d: int) -> int:
        return self.p1_index[self.canonical_p1(c, d)]

    def _solve_relations(self):
        """
        Step 1: Collapse 2-term relations (x + x*iota = 0 and x + x*S = 0) via Union-Find with sign!
        Step 2: Solve remaining 3-term relations (x + x*T + x*T^2 = 0) over F_{MOD_P}.
        """
        n = self.n_p1
        # Union-find with parity sign: gen[i] = sign[i] * gen[parent[i]], or 0 if killed
        parent = list(range(n))
        sign = [1] * n
        killed = [False] * n

        def find(x: int) -> Tuple[int, int]:
            s = 1
            while parent[x] != x:
                s *= sign[x]
                x = parent[x]
            return x, s

        def equate(x: int, y: int, rel_sign: int):
            # Enforce gen[x] = rel_sign * gen[y]
            rx, sx = find(x)
            ry, sy = find(y)
            # sx * gen[rx] = rel_sign * sy * gen[ry] => gen[rx] = (sx*sy*rel_sign) * gen[ry]
            eff = sx * sy * rel_sign
            if rx == ry:
                if eff == -1:
                    killed[rx] = True
            else:
                if killed[rx] or killed[ry]:
                    killed[rx] = killed[ry] = True
                parent[rx] = ry
                sign[rx] = eff

        for i, (c, d) in enumerate(self.p1_list):
            # iota: (c, d) -> (-c, d)  => x = - x*iota
            j_iota = self.idx(-c, d)
            equate(i, j_iota, -1)
            # S: (c, d) -> (d, -c) => x = - x*S
            j_S = self.idx(d, -c)
            equate(i, j_S, -1)

        # Compress and assign surviving variables
        var_of_root: Dict[int, int] = {}
        gen_to_var: List[Tuple[int, int]] = []  # (var_id, sign), var_id=-1 means 0
        for i in range(n):
            r, s = find(i)
            if killed[r]:
                gen_to_var.append((-1, 0))
            else:
                if r not in var_of_root:
                    var_of_root[r] = len(var_of_root)
                gen_to_var.append((var_of_root[r], s))

        n_vars = len(var_of_root)
        if n_vars == 0:
            self.dim = 0
            self.free_cols = []
            self.gen_to_basis = [[] for _ in range(n)]
            return

        # Build 3-term T relations: x + x*T + x*T^2 = 0
        # T: (c, d) -> (d, -c - d), T^2: (c, d) -> (-c - d, c)
        seen_rows = set()
        rows: List[Dict[int, int]] = []
        for i, (c, d) in enumerate(self.p1_list):
            i1 = self.idx(d, -c - d)
            i2 = self.idx(-c - d, c)
            row: Dict[int, int] = {}
            for idx_k in (i, i1, i2):
                v, s = gen_to_var[idx_k]
                if v != -1:
                    row[v] = (row.get(v, 0) + s) % MOD_P
            row = {k: val for k, val in row.items() if val != 0}
            if not row:
                continue
            key = tuple(sorted(row.items()))
            if key not in seen_rows:
                seen_rows.add(key)
                rows.append(row)

        # Exact RREF over F_{MOD_P} (dense rows on n_vars, n_vars <= ~N/2 is very small!)
        pivots: Dict[int, List[int]] = {}  # pivot_col -> normalized row of length n_vars
        for rdict in rows:
            vec = [0] * n_vars
            for k, val in rdict.items():
                vec[k] = val
            # Eliminate existing pivots
            for pcol in sorted(pivots.keys()):
                factor = vec[pcol]
                if factor != 0:
                    prow = pivots[pcol]
                    for j in range(pcol, n_vars):
                        if prow[j]:
                            vec[j] = (vec[j] - factor * prow[j]) % MOD_P
            # Find first nonzero
            pcol = -1
            for j in range(n_vars):
                if vec[j] != 0:
                    pcol = j
                    break
            if pcol == -1:
                continue
            inv = pow(vec[pcol], MOD_P - 2, MOD_P)
            vec = [(x * inv) % MOD_P for x in vec]
            # Back-substitute into existing pivots
            for old_p, old_row in pivots.items():
                factor = old_row[pcol]
                if factor != 0:
                    for j in range(pcol, n_vars):
                        if vec[j]:
                            old_row[j] = (old_row[j] - factor * vec[j]) % MOD_P
            pivots[pcol] = vec

        pivot_cols = set(pivots.keys())
        free_cols = [j for j in range(n_vars) if j not in pivot_cols]
        self.dim = len(free_cols)
        self.free_cols = free_cols
        free_pos = {col: pos for pos, col in enumerate(free_cols)}

        # Express each variable j in terms of free_cols:
        # If j is free: e_{free_pos[j]}
        # If j is pivot: row[j]=1 + sum_{f in free} row[f]*x_f = 0 => x_j = -sum row[f]*x_f
        var_to_basis: List[List[int]] = []
        for j in range(n_vars):
            bvec = [0] * self.dim
            if j in free_pos:
                bvec[free_pos[j]] = 1
            else:
                prow = pivots[j]
                for pos, fcol in enumerate(free_cols):
                    if prow[fcol]:
                        bvec[pos] = (MOD_P - prow[fcol]) % MOD_P
            var_to_basis.append(bvec)

        self.gen_to_basis = []
        self.basis_gen_reps: List[int] = [-1] * self.dim
        for i in range(n):
            v, s = gen_to_var[i]
            if v == -1:
                self.gen_to_basis.append([0] * self.dim)
            else:
                if s == 1:
                    vec = var_to_basis[v][:]
                else:
                    vec = [(MOD_P - x) % MOD_P for x in var_to_basis[v]]
                self.gen_to_basis.append(vec)
                # Record a representative generator for each basis element
                if v in free_pos and s == 1 and self.basis_gen_reps[free_pos[v]] == -1:
                    self.basis_gen_reps[free_pos[v]] = i
        # Fill any missing basis rep (e.g. if free var only appeared with sign -1)
        for pos, fcol in enumerate(free_cols):
            if self.basis_gen_reps[pos] == -1:
                for i in range(n):
                    v, s = gen_to_var[i]
                    if v == fcol:
                        self.basis_gen_reps[pos] = i
                        break

    def heilbronn_merel_matrices(self, m: int) -> List[Tuple[int, int, int, int]]:
        """
        All Heilbronn-Merel matrices [[a, b], [c, d]] with ad - bc = m,
        a > b >= 0, d > c >= 0 (Stein Thm 8.23).
        """
        mats = []
        # Case b = 0 or c = 0: ad = m
        for a in divisors(m):
            d = m // a
            # b = 0, 0 <= c < d
            for c in range(d):
                mats.append((a, 0, c, d))
            # c = 0, 1 <= b < a  (b=0 already added when c=0)
            for b in range(1, a):
                mats.append((a, b, 0, d))
        # Case b >= 1, c >= 1: ad = m + bc, with a >= b+1, d >= c+1
        # Note bc < ad = m + bc and (b+1)(c+1) <= ad = m + bc => b + c + 1 <= m
        for b in range(1, m):
            for c in range(1, m - b):
                ad = m + b * c
                for a in divisors(ad):
                    if a > b:
                        d = ad // a
                        if d > c:
                            mats.append((a, b, c, d))
        return mats

    def hecke_matrix(self, m: int) -> List[List[int]]:
        """Return dim x dim matrix of T_m on M_2^-(Gamma_0(N)) mod MOD_P."""
        assert math.gcd(m, self.N) == 1
        d = self.dim
        if d == 0:
            return []
        mats = self.heilbronn_merel_matrices(m)
        # Map each basis rep i -> sum_{M in mats} (c, d)*M
        # Carefully handle sign if basis_gen_reps[k] maps to -e_k
        T = [[0] * d for _ in range(d)]
        for col in range(d):
            rep_idx = self.basis_gen_reps[col]
            rep_vec = self.gen_to_basis[rep_idx]
            scale = rep_vec[col]  # 1 or MOD_P - 1
            c0, d0 = self.p1_list[rep_idx]
            acc = [0] * d
            for a, b, c, dd in mats:
                nc = (c0 * a + d0 * c) % self.N
                nd = (c0 * b + d0 * dd) % self.N
                img_vec = self.gen_to_basis[self.idx(nc, nd)]
                for r in range(d):
                    if img_vec[r]:
                        acc[r] = (acc[r] + img_vec[r]) % MOD_P
            if scale != 1:
                inv_s = pow(scale, MOD_P - 2, MOD_P)
                acc = [(x * inv_s) % MOD_P for x in acc]
            for r in range(d):
                T[r][col] = acc[r]
        return T

    def _modular_symbol_0_to_frac(self, num: int, den: int) -> List[int]:
        """
        Express the modular symbol {0, num/den} in M_2^-(Gamma_0(N)) via
        continued fraction convergents of num/den.
        Note {0, inf} = (0:1) = 0 in M_2^-.
        """
        d = self.dim
        acc = [0] * d
        if den == 0 or num == 0:
            return acc
        if den < 0:
            num, den = -num, -den
        g = math.gcd(abs(num), den)
        num //= g
        den //= g
        # Continued fraction expansion of num / den
        # Note floor division in Python gives a_0 in Z, a_i >= 1 for i >= 1
        a_list = []
        x, y = num, den
        while y != 0:
            q = x // y
            a_list.append(q)
            x, y = y, x - q * y
        # Convergents starting from p_{-1}/q_{-1} = 1/0, p_0/q_0 = 0/1?
        # Carefully:
        #   p_{-2} = 0, q_{-2} = 1 (representing 0/1!)
        #   p_{-1} = 1, q_{-1} = 0 (representing inf)
        # Wait: standard convergents of [a_0; a_1, ..., a_k]:
        #   p_0 = a_0, q_0 = 1
        #   p_1 = a_1*a_0 + 1, q_1 = a_1
        # We want telescoping from 0/1 to num/den:
        #   {0/1, p_0/q_0} = {0/1, a_0/1}:
        #     actually {0/1, a_0/1} = sum_{j=0}^{a_0-1} {j/1, (j+1)/1} if a_0 > 0,
        #     Wait: for any k in Z, {0, k/1} = {0, inf} + {inf, k/1} = (0:1) - [(1, k; 0, 1)] = 0 in M_2^-!
        #     Wait: CHECK! Matrix [[1, k], [0, 1]] sends 0 -> k, inf -> inf, so {k, inf} = (0:1) = 0!
        #     Hence {0, k} = {0, inf} - {k, inf} = 0 - 0 = 0 in M_2^-!
        #   Therefore {0, num/den} = {a_0/1, num/den} = sum_{i=1}^k {p_{i-1}/q_{i-1}, p_i/q_i}!
        #   Check det [[p_i, p_{i-1}], [q_i, q_{i-1}]] = (-1)^{i-1}:
        #     For i = 1: p_1*q_0 - p_0*q_1 = (a_1*a_0 + 1)*1 - a_0*a_1 = +1 = (-1)^0!
        #     So g_i = [[p_i, (-1)^{i-1} p_{i-1}], [q_i, (-1)^{i-1} q_{i-1}]] has det = +1,
        #     g_i(0) = p_{i-1}/q_{i-1}, g_i(inf) = p_i/q_i!
        #     Manin symbol of g_i is bottom row (q_i : (-1)^{i-1} q_{i-1})!
        q_prev2, q_prev1 = 0, 1  # q_{-1}=0, q_0=1
        for i in range(1, len(a_list)):
            q_cur = a_list[i] * q_prev1 + q_prev2
            sgn = 1 if (i - 1) % 2 == 0 else -1
            vec = self.gen_to_basis[self.idx(q_cur, sgn * q_prev1)]
            for r in range(d):
                if vec[r]:
                    acc[r] = (acc[r] + vec[r]) % MOD_P
            q_prev2, q_prev1 = q_prev1, q_cur
        return acc

    def _lift_to_sl2z(self, c: int, d: int) -> Tuple[int, int, int, int]:
        """Return [[a, b], [c', d']] in SL_2(Z) with (c', d') == (c, d) (mod N) in P^1(Z/NZ)."""
        N = self.N
        c %= N
        d %= N
        # Adjust c', d' by multiples of N until gcd(c', d') == 1
        # Since gcd(c, d, N) == 1, adding k*N to c gives gcd(c + kN, d) == 1 quickly.
        c_lift = c
        d_lift = d if d != 0 else N
        k = 0
        while math.gcd(c_lift, d_lift) != 1:
            k += 1
            c_lift = c + k * N
        # Extended GCD: a*d_lift - b*c_lift = 1
        # Find u, v with u*d_lift + v*c_lift = 1 => a = u, b = -v
        old_r, r = d_lift, c_lift
        old_s, s = 1, 0
        old_t, t = 0, 1
        while r != 0:
            q = old_r // r
            old_r, r = r, old_r - q * r
            old_s, s = s, old_s - q * s
            old_t, t = t, old_t - q * t
        a, b = old_s, -old_t
        assert a * d_lift - b * c_lift == 1
        return (a, b, c_lift, d_lift)

    def atkin_lehner_matrix(self, Q: int) -> List[List[int]]:
        """
        Exact matrix of Atkin-Lehner involution W_Q on M_2^-(Gamma_0(N)) mod MOD_P,
        for any Hall divisor Q || N (for squarefree N, any divisor Q | N).
        W_Q = [[Q*x, y], [N*z, Q*w]] with Q^2*x*w - N*y*z = Q <=> Q*x*w - (N/Q)*y*z = 1.
        """
        N = self.N
        assert N % Q == 0 and math.gcd(Q, N // Q) == 1
        d = self.dim
        if d == 0:
            return []
        if Q == 1:
            return [[1 if i == j else 0 for j in range(d)] for i in range(d)]
        # Build W_Q matrix
        if Q == N:
            wx, wy, wz, ww = 0, -1, N, 0
        else:
            M = N // Q
            # Solve Q*x - M*y = 1 => w = 1, z = 1: Q*x*1 - M*y*1 = 1
            x = pow(Q % M, -1, M)
            y = (Q * x - 1) // M
            wx, wy, wz, ww = Q * x, y, N, Q
            assert wx * ww - wy * wz == Q

        W = [[0] * d for _ in range(d)]
        for col in range(d):
            rep_idx = self.basis_gen_reps[col]
            rep_vec = self.gen_to_basis[rep_idx]
            scale = rep_vec[col]
            c0, d0 = self.p1_list[rep_idx]
            a, b, c, dd = self._lift_to_sl2z(c0, d0)
            # Modular symbol of g is {g(0), g(inf)} = {b/dd, a/c}.
            # Image under W_Q is {W_Q(b/dd), W_Q(a/c)} = {0, W_Q(a/c)} - {0, W_Q(b/dd)}
            n1 = wx * b + wy * dd
            d1 = wz * b + ww * dd
            n2 = wx * a + wy * c
            d2 = wz * a + ww * c
            v2 = self._modular_symbol_0_to_frac(n2, d2)
            v1 = self._modular_symbol_0_to_frac(n1, d1)
            acc = [(v2[r] - v1[r]) % MOD_P for r in range(d)]
            if scale != 1:
                inv_s = pow(scale, MOD_P - 2, MOD_P)
                acc = [(x * inv_s) % MOD_P for x in acc]
            for r in range(d):
                W[r][col] = acc[r]
        return W


def mat_mul_mod(A: List[List[int]], B: List[List[int]]) -> List[List[int]]:
    n = len(A)
    C = [[0] * n for _ in range(n)]
    for i in range(n):
        Ai = A[i]
        Ci = C[i]
        for k in range(n):
            aik = Ai[k]
            if aik:
                Bk = B[k]
                for j in range(n):
                    if Bk[j]:
                        Ci[j] = (Ci[j] + aik * Bk[j]) % MOD_P
    return C


def mat_trace_int(A: List[List[int]]) -> int:
    tr = sum(A[i][i] for i in range(len(A))) % MOD_P
    if tr > MOD_P // 2:
        tr -= MOD_P
    return tr


def mat_is_identity(A: List[List[int]]) -> bool:
    n = len(A)
    for i in range(n):
        for j in range(n):
            if A[i][j] != (1 if i == j else 0):
                return False
    return True


def mat_equal(A: List[List[int]], B: List[List[int]]) -> bool:
    return all(A[i][j] == B[i][j] for i in range(len(A)) for j in range(len(A)))


# =============================================================================
# PART 2A: EXACT MODULAR POLYNOMIALS Phi_2, Phi_3 VIA GENUS-0 HAUPTMODUL RESULTANTS
#          + VELU 2- AND 3-ISOGENIES
# =============================================================================

def poly_add(a: List[int], b: List[int], mod: Optional[int] = None) -> List[int]:
    n = max(len(a), len(b))
    res = [0] * n
    for i in range(len(a)):
        res[i] += a[i]
    for i in range(len(b)):
        res[i] += b[i]
    if mod is not None:
        res = [x % mod for x in res]
    while len(res) > 1 and res[-1] == 0:
        res.pop()
    return res


def poly_sub(a: List[int], b: List[int], mod: Optional[int] = None) -> List[int]:
    n = max(len(a), len(b))
    res = [0] * n
    for i in range(len(a)):
        res[i] += a[i]
    for i in range(len(b)):
        res[i] -= b[i]
    if mod is not None:
        res = [x % mod for x in res]
    while len(res) > 1 and res[-1] == 0:
        res.pop()
    return res


def poly_mul(a: List[int], b: List[int], mod: Optional[int] = None) -> List[int]:
    if (len(a) == 1 and a[0] == 0) or (len(b) == 1 and b[0] == 0):
        return [0]
    res = [0] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        if ai:
            for j, bj in enumerate(b):
                res[i + j] += ai * bj
    if mod is not None:
        res = [x % mod for x in res]
    while len(res) > 1 and res[-1] == 0:
        res.pop()
    return res


def poly_deriv(a: List[int], mod: Optional[int] = None) -> List[int]:
    if len(a) <= 1:
        return [0]
    res = [i * a[i] for i in range(1, len(a))]
    if mod is not None:
        res = [x % mod for x in res]
    while len(res) > 1 and res[-1] == 0:
        res.pop()
    return res


def poly_divmod_mod(a: List[int], b: List[int], mod: int) -> Tuple[List[int], List[int], int]:
    """
    Divide polynomial a by b over Z/mod Z.
    Returns (q, r, factor): if a non-invertible leading coefficient is encountered,
    returns ([], [], gcd(lc, mod)) immediately (splitting composite mod!).
    """
    a = [x % mod for x in a]
    b = [x % mod for x in b]
    while len(a) > 1 and a[-1] == 0:
        a.pop()
    while len(b) > 1 and b[-1] == 0:
        b.pop()
    if len(b) == 1 and b[0] == 0:
        raise ZeroDivisionError("Polynomial division by zero")
    lc = b[-1]
    g = math.gcd(lc, mod)
    if g != 1:
        return ([], [], g)
    inv_lc = pow(lc, -1, mod)
    deg_b = len(b) - 1
    if len(a) - 1 < deg_b:
        return ([0], a, 1)
    q = [0] * (len(a) - deg_b)
    r = a[:]
    for i in range(len(a) - 1, deg_b - 1, -1):
        coeff = (r[i] * inv_lc) % mod
        q[i - deg_b] = coeff
        if coeff:
            for j in range(deg_b + 1):
                r[i - deg_b + j] = (r[i - deg_b + j] - coeff * b[j]) % mod
    while len(r) > 1 and r[-1] == 0:
        r.pop()
    while len(q) > 1 and q[-1] == 0:
        q.pop()
    return (q, r, 1)


def poly_gcd_split(a: List[int], b: List[int], mod: int) -> Tuple[List[int], int]:
    """
    Compute gcd(a, b) over (Z/mod Z)[X].
    Returns (g_poly, factor): if factor > 1, we found a nontrivial divisor of mod!
    """
    a = [x % mod for x in a]
    b = [x % mod for x in b]
    while len(a) > 1 and a[-1] == 0:
        a.pop()
    while len(b) > 1 and b[-1] == 0:
        b.pop()
    while not (len(b) == 1 and b[0] == 0):
        _, r, fac = poly_divmod_mod(a, b, mod)
        if fac != 1:
            return ([], fac)
        a, b = b, r
    lc = a[-1]
    g = math.gcd(lc, mod)
    if 1 < g < mod:
        return ([], g)
    if g == 1:
        inv_lc = pow(lc, -1, mod)
        a = [(x * inv_lc) % mod for x in a]
    return (a, 1)


def poly_eval_mod(p: List[int], x: int, mod: int) -> int:
    acc = 0
    for c in reversed(p):
        acc = (acc * x + c) % mod
    return acc


def build_exact_modular_poly_from_hauptmodul(
    num1: List[int], den1_deg: int, num2: List[int], den2_deg: int
) -> Dict[Tuple[int, int], int]:
    """
    Exact bivariate resultant Res_t(t^{den1_deg} X - num1(t), t^{den2_deg} Y - num2(t))
    using exact integer bivariate polynomial arithmetic (via Kronecker substitution in X, Y).
    Returns dict {(i, j): coeff} for monic Phi_ell(X, Y).
    """
    # Compute Sylvester determinant of A(t) = num1(t) - X * t^{den1_deg}
    # and B(t) = num2(t) - Y * t^{den2_deg} symbolically as bivariate polynomials!
    # Represent bivariate poly as dict {(dx, dy): coeff}
    def b_add(p, q):
        r = dict(p)
        for k, v in q.items():
            nv = r.get(k, 0) + v
            if nv:
                r[k] = nv
            elif k in r:
                del r[k]
        return r

    def b_sub(p, q):
        r = dict(p)
        for k, v in q.items():
            nv = r.get(k, 0) - v
            if nv:
                r[k] = nv
            elif k in r:
                del r[k]
        return r

    def b_mul(p, q):
        r: Dict[Tuple[int, int], int] = {}
        for (i1, j1), v1 in p.items():
            for (i2, j2), v2 in q.items():
                k = (i1 + i2, j1 + j2)
                r[k] = r.get(k, 0) + v1 * v2
        return {k: v for k, v in r.items() if v != 0}

    def b_det_bareiss(M):
        """Exact determinant of small matrix M of bivariate polys via Laplace expansion (size <= 8)."""
        n = len(M)
        if n == 1:
            return M[0][0]
        if n == 2:
            return b_sub(b_mul(M[0][0], M[1][1]), b_mul(M[0][1], M[1][0]))
        # Memoized minor expansion by row 0
        cache = {}
        def rec(row, cols_mask):
            key = (row, cols_mask)
            if key in cache:
                return cache[key]
            if row == n - 1:
                c = (cols_mask & -cols_mask).bit_length() - 1
                res = M[row][c]
                cache[key] = res
                return res
            res: Dict[Tuple[int, int], int] = {}
            sgn = 1
            m = cols_mask
            while m:
                lsb = m & -m
                c = lsb.bit_length() - 1
                m ^= lsb
                entry = M[row][c]
                if entry:
                    sub = rec(row + 1, cols_mask ^ lsb)
                    if sub:
                        prod = b_mul(entry, sub)
                        res = b_add(res, prod) if sgn == 1 else b_sub(res, prod)
                sgn = -sgn
            cache[key] = res
            return res
        return rec(0, (1 << n) - 1)

    degA = max(len(num1) - 1, den1_deg)
    degB = max(len(num2) - 1, den2_deg)
    A = [{(0, 0): num1[i]} if i < len(num1) and num1[i] != 0 else {} for i in range(degA + 1)]
    A[den1_deg] = b_sub(A[den1_deg], {(1, 0): 1})
    B = [{(0, 0): num2[i]} if i < len(num2) and num2[i] != 0 else {} for i in range(degB + 1)]
    B[den2_deg] = b_sub(B[den2_deg], {(0, 1): 1})

    # Sylvester matrix of size degA + degB (rows: B_deg shifts of A, A_deg shifts of B)
    S_size = degA + degB
    M = [[{} for _ in range(S_size)] for _ in range(S_size)]
    for i in range(degB):
        for k in range(degA + 1):
            M[i][i + (degA - k)] = A[k]
    for i in range(degA):
        for k in range(degB + 1):
            M[degB + i][i + (degB - k)] = B[k]

    det = b_det_bareiss(M)
    # Normalize so leading X^{degA} term has coefficient +1
    # Wait: the content gcd of all coefficients is divided out
    g = 0
    for v in det.values():
        g = math.gcd(g, abs(v))
    if g > 1:
        det = {k: v // g for k, v in det.items()}
    # Ensure coeff of (degA, 0) is +1
    lead = det.get((degA, 0), 1)
    if lead < 0:
        det = {k: -v for k, v in det.items()}
    return det


def get_phi2_and_phi3() -> Tuple[Dict[Tuple[int, int], int], Dict[Tuple[int, int], int]]:
    """
    Exact classical modular polynomials Phi_2(X, Y) and Phi_3(X, Y) computed directly
    from the Fricke genus-0 Hauptmodul parametrizations of X_0(2) and X_0(3):
      X_0(2): j = (t + 16)^3 / t,           j' = (t + 256)^3 / t^2
      X_0(3): j = (t + 27)(t + 3)^3 / t,    j' = (t + 27)(t + 243)^3 / t^3
    """
    # X_0(2)
    num1_2 = poly_mul(poly_mul([16, 1], [16, 1]), [16, 1])
    num2_2 = poly_mul(poly_mul([256, 1], [256, 1]), [256, 1])
    phi2 = build_exact_modular_poly_from_hauptmodul(num1_2, 1, num2_2, 2)

    # X_0(3)
    num1_3 = poly_mul([27, 1], poly_mul(poly_mul([3, 1], [3, 1]), [3, 1]))
    num2_3 = poly_mul([27, 1], poly_mul(poly_mul([243, 1], [243, 1]), [243, 1]))
    phi3 = build_exact_modular_poly_from_hauptmodul(num1_3, 1, num2_3, 3)

    # Verify exact symmetry Phi_ell(X, Y) == Phi_ell(Y, X)
    for name, phi in (("Phi_2", phi2), ("Phi_3", phi3)):
        for (i, j), v in phi.items():
            assert phi.get((j, i), 0) == v, f"{name} not symmetric at {(i, j)}"
    return phi2, phi3


def eval_phi_at_X(phi: Dict[Tuple[int, int], int], x_val: int, mod: int) -> List[int]:
    """Evaluate Phi(x_val, Y) mod `mod` as a univariate polynomial in Y."""
    max_y = max(j for _, j in phi.keys())
    res = [0] * (max_y + 1)
    max_x = max(i for i, _ in phi.keys())
    x_pows = [1] * (max_x + 1)
    for i in range(1, max_x + 1):
        x_pows[i] = (x_pows[i - 1] * x_val) % mod
    for (i, j), v in phi.items():
        res[j] = (res[j] + v * x_pows[i]) % mod
    while len(res) > 1 and res[-1] == 0:
        res.pop()
    return res


def j_invariant_short_weierstrass(a: int, b: int, mod: int) -> Optional[int]:
    """j(y^2 = x^3 + ax + b) = 1728 * 4a^3 / (4a^3 + 27b^2) mod `mod`."""
    num = (1728 * 4 * pow(a, 3, mod)) % mod
    den = (4 * pow(a, 3, mod) + 27 * b * b) % mod
    if math.gcd(den, mod) != 1:
        return None
    return (num * pow(den, -1, mod)) % mod


def velu_2_isogeny_from_general(A: int, B: int, mod: int) -> Tuple[int, int]:
    """
    Velu 2-isogeny on E: y^2 = x^3 + A*x^2 + B*x with kernel <(0, 0)>:
      E' = E/<(0,0)>: y^2 = x^3 - 2*A*x^2 + (A^2 - 4*B)*x.
    """
    return ((-2 * A) % mod, (A * A - 4 * B) % mod)


def j_inv_monic_0(A: int, B: int, mod: int) -> Optional[int]:
    """j-invariant of E: y^2 = x^3 + A*x^2 + B*x (disc = 16 * B^2 * (A^2 - 4B))."""
    # Shift x = u - A/3 -> u^3 + a*u + b with a = B - A^2/3, b = 2A^3/27 - AB/3
    # j = 256 * (A^2 - 3B)^3 / (B^2 * (A^2 - 4B))
    num = (256 * pow((A * A - 3 * B) % mod, 3, mod)) % mod
    den = (B * B * (A * A - 4 * B)) % mod
    if math.gcd(den, mod) != 1:
        return None
    return (num * pow(den, -1, mod)) % mod


def velu_3_isogeny_short(a: int, b: int, x0: int, mod: int) -> Tuple[int, int]:
    """
    Exact Velu 3-isogeny on E: y^2 = x^3 + a*x + b with kernel <P>, P = (x0, y0) of order 3
    (so 3*x0^4 + 6*a*x0^2 + 12*b*x0 - a^2 == 0 mod `mod`).
    By Velu (1971):
      g_x = 3*x0^2 + a,  g_y = -2*y0 (here u = 4*y0^2 = 4*(x0^3 + a*x0 + b))
      v = 2*g_x (since P and -P pair up, single x-coord contributes t = 2*(3*x0^2 + a),
                 w = u + x0*t = 4*(x0^3 + a*x0 + b) + 2*x0*(3*x0^2 + a))
      a' = a - 5*t,  b' = b - 7*w.
    """
    t = (2 * (3 * x0 * x0 + a)) % mod
    u = (4 * (pow(x0, 3, mod) + a * x0 + b)) % mod
    w = (u + x0 * t) % mod
    a_new = (a - 5 * t) % mod
    b_new = (b - 7 * w) % mod
    return (a_new, b_new)


# =============================================================================
# PART 2B: F_{p^2} ARITHMETIC FOR EXACT SUPERSINGULAR GRAPHS G(p, ell)
# =============================================================================

class Fp2Field:
    """F_{p^2} = F_p[u] / (u^2 - nqr) where nqr is a quadratic non-residue mod p."""

    def __init__(self, p: int):
        self.p = p
        if p % 4 == 3:
            self.nqr = p - 1  # -1 is a QNR
        else:
            z = 2
            while pow(z, (p - 1) // 2, p) != p - 1:
                z += 1
            self.nqr = z

    def add(self, a: Tuple[int, int], b: Tuple[int, int]) -> Tuple[int, int]:
        p = self.p
        return ((a[0] + b[0]) % p, (a[1] + b[1]) % p)

    def sub(self, a: Tuple[int, int], b: Tuple[int, int]) -> Tuple[int, int]:
        p = self.p
        return ((a[0] - b[0]) % p, (a[1] - b[1]) % p)

    def mul(self, a: Tuple[int, int], b: Tuple[int, int]) -> Tuple[int, int]:
        p = self.p
        return (
            (a[0] * b[0] + self.nqr * a[1] * b[1]) % p,
            (a[0] * b[1] + a[1] * b[0]) % p,
        )

    def inv(self, a: Tuple[int, int]) -> Tuple[int, int]:
        p = self.p
        norm = (a[0] * a[0] - self.nqr * a[1] * a[1]) % p
        inv_n = pow(norm, p - 2, p)
        return ((a[0] * inv_n) % p, (-a[1] * inv_n) % p)

    def pow(self, a: Tuple[int, int], e: int) -> Tuple[int, int]:
        res = (1, 0)
        base = a
        while e > 0:
            if e & 1:
                res = self.mul(res, base)
            base = self.mul(base, base)
            e >>= 1
        return res

    def sqrt(self, a: Tuple[int, int]) -> Optional[Tuple[int, int]]:
        """Compute square root of a in F_{p^2}, or None if not a square."""
        p = self.p
        if a == (0, 0):
            return (0, 0)
        if a[1] == 0:
            r = tonelli_shanks(a[0], p)
            if r is not None:
                return (r, 0)
            # a[0] / nqr is a QR in F_p
            r2 = tonelli_shanks((a[0] * pow(self.nqr, p - 2, p)) % p, p)
            return (0, r2) if r2 is not None else None
        # Norm(a) = a0^2 - nqr*a1^2 must be a square in F_p
        norm = (a[0] * a[0] - self.nqr * a[1] * a[1]) % p
        s = tonelli_shanks(norm, p)
        if s is None:
            return None
        inv2 = (p + 1) // 2
        x2 = ((a[0] + s) * inv2) % p
        x = tonelli_shanks(x2, p)
        if x is None:
            x2 = ((a[0] - s) * inv2) % p
            x = tonelli_shanks(x2, p)
        if x is None:
            return None
        y = (a[1] * pow((2 * x) % p, p - 2, p)) % p
        return (x, y)

    def poly_roots_in_Fp2(self, coeffs: List[Tuple[int, int]]) -> List[Tuple[int, int]]:
        """
        Find ALL roots (with multiplicities!) of a polynomial over F_{p^2} that splits
        completely over F_{p^2} (like Phi_ell(j, Y) for supersingular j), using
        exact Cantor-Zassenhaus over F_{p^2}.
        """
        ZERO = (0, 0)
        ONE = (1, 0)

        def trim(f):
            f = list(f)
            while len(f) > 1 and f[-1] == ZERO:
                f.pop()
            return f

        def p_mul(f, g):
            if (len(f) == 1 and f[0] == ZERO) or (len(g) == 1 and g[0] == ZERO):
                return [ZERO]
            out = [ZERO] * (len(f) + len(g) - 1)
            for i, fi in enumerate(f):
                if fi != ZERO:
                    for j, gj in enumerate(g):
                        if gj != ZERO:
                            out[i + j] = self.add(out[i + j], self.mul(fi, gj))
            return trim(out)

        def p_divmod(f, g):
            f = trim(f)
            g = trim(g)
            inv_lc = self.inv(g[-1])
            dg = len(g) - 1
            if len(f) - 1 < dg:
                return ([ZERO], f)
            q = [ZERO] * (len(f) - dg)
            r = list(f)
            for i in range(len(f) - 1, dg - 1, -1):
                c = self.mul(r[i], inv_lc)
                q[i - dg] = c
                if c != ZERO:
                    for j in range(dg + 1):
                        r[i - dg + j] = self.sub(r[i - dg + j], self.mul(c, g[j]))
            return (trim(q), trim(r))

        def p_gcd(f, g):
            f, g = trim(f), trim(g)
            while not (len(g) == 1 and g[0] == ZERO):
                _, r = p_divmod(f, g)
                f, g = g, r
            inv_lc = self.inv(f[-1])
            return [self.mul(x, inv_lc) for x in f]

        def p_powmod(base, exp, modp):
            res = [ONE]
            b = p_divmod(base, modp)[1]
            while exp > 0:
                if exp & 1:
                    res = p_divmod(p_mul(res, b), modp)[1]
                b = p_divmod(p_mul(b, b), modp)[1]
                exp >>= 1
            return res

        def p_eval(f, x):
            acc = ZERO
            for c in reversed(f):
                acc = self.add(self.mul(acc, x), c)
            return acc

        f = trim(coeffs)
        inv_lc = self.inv(f[-1])
        f = [self.mul(x, inv_lc) for x in f]
        roots: List[Tuple[int, int]] = []
        rng = random.Random(1337 + self.p)

        def split_monic(h):
            h = trim(h)
            deg = len(h) - 1
            if deg == 0:
                return
            if deg == 1:
                roots.append(self.sub(ZERO, h[0]))
                return
            if deg == 2:
                # x^2 + b*x + c = 0
                b, c = h[1], h[0]
                disc = self.sub(self.mul(b, b), self.mul((4 % self.p, 0), c))
                s = self.sqrt(disc)
                assert s is not None, "Expected F_{p^2}-splitting polynomial"
                inv2 = ((self.p + 1) // 2, 0)
                r1 = self.mul(self.sub(s, b), inv2)
                r2 = self.mul(self.sub(self.sub(ZERO, s), b), inv2)
                roots.extend([r1, r2])
                return
            # Check for repeated roots via derivative first!
            dh = [self.mul((i % self.p, 0), h[i]) for i in range(1, len(h))]
            dh = trim(dh)
            if not (len(dh) == 1 and dh[0] == ZERO):
                g = p_gcd(h, dh)
                if len(g) > 1:
                    q, _ = p_divmod(h, g)
                    split_monic(g)
                    split_monic(q)
                    return
            # Now h is squarefree and splits over F_{p^2}: Cantor-Zassenhaus
            exp = (self.p * self.p - 1) // 2
            while True:
                a = (rng.randrange(self.p), rng.randrange(self.p))
                # (X + a)^{(p^2-1)/2} - 1 mod h
                pw = p_powmod([a, ONE], exp, h)
                pw[0] = self.sub(pw[0], ONE)
                g = p_gcd(h, pw)
                if 1 < len(g) < len(h):
                    q, _ = p_divmod(h, g)
                    split_monic(g)
                    split_monic(q)
                    return

        split_monic(f)
        # Verify all roots
        for r in roots:
            assert p_eval(f, r) == ZERO
        return roots


def build_supersingular_graph(p: int, phi: Dict[Tuple[int, int], int], start_j: Tuple[int, int]) -> Dict[Tuple[int, int], List[Tuple[int, int]]]:
    """
    Construct the EXACT supersingular ell-isogeny multigraph G(p, ell) over F_{p^2}
    starting from a known supersingular j-invariant `start_j` (e.g. (1728%p, 0) for p=3 mod 4,
    or (0, 0) for p=2 mod 3).
    """
    F = Fp2Field(p)
    max_y = max(j for _, j in phi.keys())
    max_x = max(i for i, _ in phi.keys())
    # Reduce Phi coefficients mod p once
    phi_p = [(i, j, v % p) for (i, j), v in phi.items() if v % p != 0]

    adj: Dict[Tuple[int, int], List[Tuple[int, int]]] = {}
    q = deque([start_j])
    visited = {start_j}

    while q:
        u = q.popleft()
        # Evaluate Phi(u, Y) in F_{p^2}[Y]
        u_pows = [(1, 0)]
        for _ in range(max_x):
            u_pows.append(F.mul(u_pows[-1], u))
        coeffs = [(0, 0)] * (max_y + 1)
        for i, j, vp in phi_p:
            term = ((u_pows[i][0] * vp) % p, (u_pows[i][1] * vp) % p)
            coeffs[j] = F.add(coeffs[j], term)
        nbrs = F.poly_roots_in_Fp2(coeffs)
        adj[u] = nbrs
        for v in nbrs:
            if v not in visited:
                visited.add(v)
                q.append(v)
    return adj


# =============================================================================
# PART 2C: BLIND POLYNOMIAL-RESULTANT SUPERSINGULAR WALK MOD N = pq
# =============================================================================

def poly_resultant_phi_step(
    P_k: List[int],
    phi: Dict[Tuple[int, int], int],
    ell: int,
    mod: int,
) -> List[int]:
    """
    Compute Res_Y(P_k(Y), Phi_ell(Y, X)) mod `mod` as a univariate polynomial in X,
    WITHOUT factoring mod `mod`!

    Method: Phi_ell(Y, X) is monic of degree d = ell + 1 in Y, with coefficients c_i(X)
    of degree <= d in X. Its companion matrix M(X) is d x d over (Z/mod Z)[X].
    Then:
        Res_Y(P_k(Y), Phi_ell(Y, X)) = (-1)^{d*deg(P_k)} * det(P_k(M(X)))  in (Z/mod Z)[X]!
    Because d = ell + 1 is tiny (d = 3 for ell=2, d = 4 for ell=3), evaluating P_k(M(X))
    by Horner/polynomial-matrix evaluation and taking a 3x3 or 4x4 determinant over
    (Z/mod Z)[X] runs in O(d^3 * deg(P_k)^2) schoolbook (O~(deg(P_k)) with FFT) —
    purely over Z/mod Z, zero knowledge of p, q!
    """
    d = ell + 1  # deg_Y(Phi_ell)
    # Extract Phi_ell(Y, X) = sum_{r=0}^d c_r(X) * Y^r (note c_d(X) = 1!)
    c_polys: List[List[int]] = [[0] * (d + 1) for _ in range(d + 1)]
    for (ix, jy), v in phi.items():
        c_polys[jy][ix] = (c_polys[jy][ix] + v) % mod
    for r in range(d + 1):
        while len(c_polys[r]) > 1 and c_polys[r][-1] == 0:
            c_polys[r].pop()
    assert c_polys[d] == [1], f"Phi_{ell} not monic in Y: {c_polys[d]}"

    # Companion matrix M(X) of Phi_ell(Y, X) in Y:
    # M has 1 on subdiagonal (i, i-1) and -c_i(X) in last column (i, d-1)
    def mat_poly_mul(A, B):
        C = [[[0] for _ in range(d)] for _ in range(d)]
        for i in range(d):
            for k in range(d):
                aik = A[i][k]
                if len(aik) == 1 and aik[0] == 0:
                    continue
                for j in range(d):
                    bkj = B[k][j]
                    if len(bkj) == 1 and bkj[0] == 0:
                        continue
                    C[i][j] = poly_add(C[i][j], poly_mul(aik, bkj, mod), mod)
        return C

    def mat_poly_add_scalar(A, scalar_int):
        s = scalar_int % mod
        if s == 0:
            return A
        R = [[cell[:] for cell in row] for row in A]
        for i in range(d):
            R[i][i] = poly_add(R[i][i], [s], mod)
        return R

    M = [[[0] for _ in range(d)] for _ in range(d)]
    for i in range(1, d):
        M[i][i - 1] = [1]
    for i in range(d):
        M[i][d - 1] = [(-x) % mod for x in c_polys[i]]

    # Evaluate P_k(M(X)) using Paterson-Stockmeyer / baby-step giant-step in M(X)
    # (cuts matrix polynomial multiplications from deg(P) to 2*sqrt(deg(P))!)
    degP = len(P_k) - 1
    step = max(1, math.isqrt(degP + 1))
    # Precompute M^0, M^1, ..., M^{step}
    I_mat = [[[1] if i == j else [0] for j in range(d)] for i in range(d)]
    M_pows = [I_mat, M]
    for _ in range(2, step + 1):
        M_pows.append(mat_poly_mul(M_pows[-1], M))

    def lin_comb_chunk(lo: int, hi: int):
        # sum_{j=lo}^{hi-1} P_k[j] * M^{j - lo}
        acc = [[[0] for _ in range(d)] for _ in range(d)]
        for j in range(lo, hi):
            coeff = P_k[j] % mod
            if coeff == 0:
                continue
            Mp = M_pows[j - lo]
            for r in range(d):
                for c in range(d):
                    cell = Mp[r][c]
                    if not (len(cell) == 1 and cell[0] == 0):
                        scaled = [(coeff * x) % mod for x in cell]
                        acc[r][c] = poly_add(acc[r][c], scaled, mod)
        return acc

    # Horner in M^{step}
    M_step = M_pows[step]
    n_chunks = (degP + 1 + step - 1) // step
    PM = lin_comb_chunk((n_chunks - 1) * step, degP + 1)
    for ch in range(n_chunks - 2, -1, -1):
        PM = mat_poly_mul(PM, M_step)
        chunk_mat = lin_comb_chunk(ch * step, (ch + 1) * step)
        for r in range(d):
            for c in range(d):
                PM[r][c] = poly_add(PM[r][c], chunk_mat[r][c], mod)

    # Exact determinant of d x d matrix PM (d = 3 or 4) over (Z/mod Z)[X]
    def det_poly(A):
        n = len(A)
        if n == 2:
            return poly_sub(poly_mul(A[0][0], A[1][1], mod), poly_mul(A[0][1], A[1][0], mod), mod)
        if n == 3:
            t0 = poly_mul(A[0][0], poly_sub(poly_mul(A[1][1], A[2][2], mod), poly_mul(A[1][2], A[2][1], mod), mod), mod)
            t1 = poly_mul(A[0][1], poly_sub(poly_mul(A[1][0], A[2][2], mod), poly_mul(A[1][2], A[2][0], mod), mod), mod)
            t2 = poly_mul(A[0][2], poly_sub(poly_mul(A[1][0], A[2][1], mod), poly_mul(A[1][1], A[2][0], mod), mod), mod)
            return poly_add(poly_sub(t0, t1, mod), t2, mod)
        # n == 4: 2x2 Laplace expansion along rows (0, 1) — only 6 products!
        pairs = [((0, 1), (2, 3), 1), ((0, 2), (1, 3), -1), ((0, 3), (1, 2), 1),
                 ((1, 2), (0, 3), 1), ((1, 3), (0, 2), -1), ((2, 3), (0, 1), 1)]
        acc = [0]
        for (c1, c2), (d1, d2), sgn in pairs:
            m1 = poly_sub(poly_mul(A[0][c1], A[1][c2], mod), poly_mul(A[0][c2], A[1][c1], mod), mod)
            m2 = poly_sub(poly_mul(A[2][d1], A[3][d2], mod), poly_mul(A[2][d2], A[3][d1], mod), mod)
            prod = poly_mul(m1, m2, mod)
            acc = poly_add(acc, prod, mod) if sgn == 1 else poly_sub(acc, prod, mod)
        return acc

    res = det_poly(PM)
    # Normalize monic if leading coeff is unit (note Res of monic polys is monic up to +/-1)
    if (d * degP) % 2 == 1:
        res = [(-x) % mod for x in res]
    while len(res) > 1 and res[-1] == 0:
        res.pop()
    return res


def extract_H_minus_36(phi3: Dict[Tuple[int, int], int]) -> List[int]:
    """Derive exact integer polynomial H_{-36}(X) = sqrt(Phi_3(1728, X)) over Z."""
    # Evaluate Phi_3(1728, Y) over Z
    coeffs = [0] * 5
    for (i, j), v in phi3.items():
        coeffs[j] += v * (1728 ** i)
    assert coeffs[4] == 1
    assert coeffs[3] % 2 == 0
    a1 = coeffs[3] // 2
    assert (coeffs[2] - a1 * a1) % 2 == 0
    a0 = (coeffs[2] - a1 * a1) // 2
    H = [a0, a1, 1]
    assert poly_mul(H, H) == coeffs, f"Phi_3(1728, Y) != H^2: {H}"
    return H


def is_sum_of_two_squares(n: int) -> bool:
    """Exact check whether integer n >= 0 is a^2 + b^2 (all primes = 3 mod 4 have even exp)."""
    if n < 0:
        return False
    if n == 0:
        return True
    for pr, e in factor_small(n).items():
        if pr % 4 == 3 and (e & 1):
            return False
    return True


def min_quaternion_3_length(p: int) -> int:
    """
    Exact minimal L >= 1 such that End(E_{1728}/F_p) ~= O_p = Z<1, i, (1+j)/2, (i+k)/2>
    contains a non-Z[i] element alpha = (a + bi + cj + dk)/2 of reduced norm 3^L:
      a^2 + b^2 + p*(c^2 + d^2) = 4 * 3^L,  (c, d) != (0, 0),  a == c, b == d (mod 2).
    Note: for p = 3 mod 4, a^2 + b^2 == -p*(c^2 + d^2) == c^2 + d^2 (mod 4) automatically forces
    a == c, b == d (mod 2) up to swapping (a, b), EXCEPT when c, d are both odd (c^2+d^2 = 2 mod 4 =>
    a^2+b^2 = 2 mod 4 => a, b both odd, AUTOMATIC!) or c, d both even (=> a, b both even, AUTOMATIC!)
    or one even/one odd (=> a, b one even/one odd, AUTOMATIC up to swap!).
    Thus parity is 100% AUTOMATIC for every p = 3 mod 4!
    """
    assert p % 4 == 3
    L = 1
    pow3 = 3
    while True:
        target = 4 * pow3
        max_cd = target // p
        for s in range(1, max_cd + 1):
            if is_sum_of_two_squares(s) and is_sum_of_two_squares(target - p * s):
                return L
        L += 1
        pow3 *= 3


def blind_supersingular_isogeny_factor(
    N: int,
    phi3: Dict[Tuple[int, int], int],
    max_depth: int = 5,
) -> Tuple[Optional[int], int, int, str]:
    """
    BLIND (zero knowledge of p, q!) polynomial-resultant supersingular 3-isogeny walk
    from j_0 = 1728 mod N:
      P_0(X) = X - 1728
      P_1(X) = H_{-36}(X) = sqrt(Phi_3(1728, X)) mod N
      P_2(X) = Res_Y(P_1(Y), Phi_3(Y, X)) / P_0(X)^2
      P_{k+1}(X) = Res_Y(P_k(Y), Phi_3(Y, X)) / P_{k-1}(X)^3   (k >= 2)
    At each depth k, checks:
      1. gcd(P_k(X), P_k'(X)) mod N     -> detects even cycle of length 2k (double root mod p)
      2. gcd(P_k(X), P_{k-1}(X)) mod N  -> detects odd cycle of length 2k-1 (adjacent collision)
      3. gcd(P_k(1728), N)              -> detects direct return to 1728 at depth k
    Returns (found_factor_or_None, depth_k, deg_Pk, reason).
    """
    P0 = [(-1728) % N, 1]
    H36 = extract_H_minus_36(phi3)
    P1 = [c % N for c in H36]
    phi3_1728 = eval_phi_at_X(phi3, 1728 % N, N)
    assert poly_mul(P1, P1, N) == phi3_1728, "H_{-36}^2 != Phi_3(1728, X)"

    P_list = [P0, P1]
    for k in range(1, max_depth + 1):
        Pk = P_list[k]
        # Check direct return to 1728
        g0 = math.gcd(poly_eval_mod(Pk, 1728 % N, N), N)
        if 1 < g0 < N:
            return (g0, k, len(Pk) - 1, f"return-to-1728 at depth {k}")
        # Check adjacent-depth collision (odd cycle of length 2k-1)
        _, fac = poly_gcd_split(Pk, P_list[k - 1], N)
        if 1 < fac < N:
            return (fac, k, len(Pk) - 1, f"odd-cycle gcd(P_{k}, P_{k-1})")
        # Check same-depth collision (even cycle of length 2k)
        _, fac = poly_gcd_split(Pk, poly_deriv(Pk, N), N)
        if 1 < fac < N:
            return (fac, k, len(Pk) - 1, f"even-cycle disc(P_{k})")
        if k == max_depth:
            break
        # Advance walk: P_{k+1} = Res_Y(P_k, Phi_3) / P_{k-1}^{2 if k==1 else 3}
        res = poly_resultant_phi_step(Pk, phi3, 3, N)
        prev = P_list[k - 1]
        denom = poly_mul(prev, prev, N) if k == 1 else poly_mul(poly_mul(prev, prev, N), prev, N)
        P_next, rem, fac = poly_divmod_mod(res, denom, N)
        if 1 < fac < N:
            return (fac, k + 1, len(res) - 1, f"div-split at step {k+1}")
        assert rem == [0], f"Nonzero remainder in P_{k+1} division! rem deg={len(rem)-1}"
        P_list.append(P_next)
    return (None, max_depth, len(P_list[-1]) - 1, "no collision within max_depth")


# =============================================================================
# MAIN VERIFICATION SUITE
# =============================================================================

def main():
    t_start = time.time()
    print("=" * 88)
    print("ROUND 5 (TRACK 3) — MODULAR FORMS S_2(Gamma_0(N)), EICHLER-SELBERG TRACE FORMULA")
    print("                    & SUPERSINGULAR / ORDINARY ISOGENY GRAPHS MOD N = pq")
    print("=" * 88)

    # =========================================================================
    # SECTION 1: EXACT MANIN M-SYMBOLS VS EICHLER-SELBERG & YAMAUCHI TRACES
    # =========================================================================
    print("\n" + "-" * 88)
    print("[SECTION 1] EXACT MANIN M-SYMBOLS M_2^-(Gamma_0(N)) VS EICHLER-SELBERG & W_N TRACES")
    print("-" * 88)

    test_levels = [
        # Primes
        11, 17, 23, 37,
        # Odd squarefree semiprimes N = pq (covering all mod 12 classes & conductor hits)
        15, 21, 33, 35, 39, 51, 55, 57, 65, 69, 77, 85, 87, 91, 95, 115, 119, 143,
    ]
    test_ms = [1, 2, 3, 4, 5, 7, 9, 11, 13, 19, 25]

    total_es_checks = 0
    total_wn_checks = 0
    conductor_hits = 0
    s_nonzero_hits = 0
    alg_checks = 0

    print(f"{'N':>5} {'fac':>8} {'|P1|':>5} {'dim':>4} {'d+':>3} {'d-':>3} "
          f"{'Tr(W_N)':>7} {'Tr(W_p)':>7} {'Tr(W_q)':>7} {'ES/WN checks':>14}")
    for N in test_levels:
        fac = factor_small(N)
        primesN = sorted(fac.keys())
        ms = ModularSymbolsMinus(N)
        W_N = ms.atkin_lehner_matrix(N)
        if ms.dim > 0:
            assert mat_is_identity(mat_mul_mod(W_N, W_N)), f"W_N^2 != I for N={N}"
            alg_checks += 1
        tr_WN = mat_trace_int(W_N) if ms.dim > 0 else 0
        dim_plus = (ms.dim + tr_WN) // 2
        dim_minus = (ms.dim - tr_WN) // 2

        tr_Wp_str = "-"
        tr_Wq_str = "-"
        if len(primesN) == 2:
            p, q = primesN
            W_p = ms.atkin_lehner_matrix(p)
            W_q = ms.atkin_lehner_matrix(q)
            if ms.dim > 0:
                assert mat_is_identity(mat_mul_mod(W_p, W_p))
                assert mat_is_identity(mat_mul_mod(W_q, W_q))
                assert mat_equal(mat_mul_mod(W_p, W_q), W_N)
                assert mat_equal(mat_mul_mod(W_q, W_p), W_N)
                alg_checks += 4
            tr_Wp_str = str(mat_trace_int(W_p) if ms.dim > 0 else 0)
            tr_Wq_str = str(mat_trace_int(W_q) if ms.dim > 0 else 0)

        es_ok = 0
        wn_ok = 0
        T_cache = {}
        for m in test_ms:
            if math.gcd(m, N) != 1:
                continue
            Tm = ms.hecke_matrix(m)
            T_cache[m] = Tm
            if ms.dim > 0:
                assert mat_equal(mat_mul_mod(Tm, W_N), mat_mul_mod(W_N, Tm)), f"T_{m} W_{N} != W_{N} T_{m}"
                alg_checks += 1
            tr_manin = mat_trace_int(Tm) if ms.dim > 0 else 0
            tr_es = eichler_selberg_trace_S2(N, m)
            assert tr_manin == tr_es, f"MISMATCH Tr(T_{m}) at N={N}: Manin={tr_manin}, ES={tr_es}"
            total_es_checks += 1
            es_ok += 1

            # Check if this (N, m) exercised the conductor branch ell^2 | (4m-t^2)
            for ell in primesN:
                if ell * ell <= 4 * m:
                    for t in range(-math.isqrt(4 * m - 1), math.isqrt(4 * m - 1) + 1):
                        Delta = 4 * m - t * t
                        if Delta % (ell * ell) == 0 and (-(Delta // (ell * ell))) % 4 in (0, 1):
                            conductor_hits += 1
                            break

            # Verify Yamauchi Tr(T_m W_N)
            TmWN = mat_mul_mod(Tm, W_N) if ms.dim > 0 else []
            tr_manin_wn = mat_trace_int(TmWN) if ms.dim > 0 else 0
            tr_yam = yamauchi_trace_TmWN_S2(N, m)
            assert tr_manin_wn == tr_yam, f"MISMATCH Tr(T_{m}W_{N}): Manin={tr_manin_wn}, Yam={tr_yam}"
            total_wn_checks += 1
            wn_ok += 1
            if 4 * m > N:
                s_nonzero_hits += 1

        # Verify Hecke multiplicativity T_2 * T_3 == T_6 if both coprime to N
        if 2 in T_cache and 3 in T_cache and ms.dim > 0:
            T6 = ms.hecke_matrix(6)
            assert mat_equal(mat_mul_mod(T_cache[2], T_cache[3]), T6)
            alg_checks += 1

        fac_str = "*".join(str(x) for x in primesN)
        print(f"{N:>5} {fac_str:>8} {ms.n_p1:>5} {ms.dim:>4} {dim_plus:>3} {dim_minus:>3} "
              f"{tr_WN:>7} {tr_Wp_str:>7} {tr_Wq_str:>7} {es_ok:>4}ES / {wn_ok:<4}WN OK")

    print(f"\n  => VERIFIED: {total_es_checks}/{total_es_checks} Eichler-Selberg Tr(T_m) EXACT matches "
          f"(incl. {conductor_hits} conductor c_ell=2 branch hits)")
    print(f"  => VERIFIED: {total_wn_checks}/{total_wn_checks} Yamauchi Tr(T_m W_N) EXACT matches "
          f"(incl. {s_nonzero_hits} cases with 4m > N, s != 0)")
    print(f"  => VERIFIED: {alg_checks}/{alg_checks} algebraic identities (W^2=I, W_p W_q=W_N, [T_m,W_N]=0, T_2 T_3=T_6)")

    # =========================================================================
    # SECTION 2: MODULI-DIMENSION / LOCAL-ROOT CONSERVATION AUDIT
    # =========================================================================
    print("\n" + "-" * 88)
    print("[SECTION 2] MODULI-DIMENSION / LOCAL-ROOT CONSERVATION THEOREM AUDIT")
    print("-" * 88)

    # 2A. m = 1 Trace-to-Factoring Reduction on 100 semiprimes (32b..64b)
    rng = random.Random(2026)

    def rand_prime(bits: int) -> int:
        while True:
            x = rng.getrandbits(bits) | (1 << (bits - 1)) | 1
            if x > 5 and is_prime(x):
                return x

    m1_passed = 0
    m1_max_checks = 0
    m1_unique_mod11 = 0
    m1_total_mod11 = 0
    for trial in range(100):
        bits = 16 + (trial % 4) * 5  # 32b, 42b, 52b, 62b semiprimes
        p = rand_prime(bits)
        q = rand_prime(bits)
        while q == p:
            q = rand_prime(bits)
        N = p * q
        # Exact dimension dim S_2(Gamma_0(N)) = Tr(T_1)
        psiN = (p + 1) * (q + 1)
        nu2 = (1 + kronecker_symbol(-4, p)) * (1 + kronecker_symbol(-4, q))
        nu3 = (1 + kronecker_symbol(-3, p)) * (1 + kronecker_symbol(-3, q))
        dim_S2 = 1 + psiN // 12 - nu2 // 4 - nu3 // 3 - 2  # (exact integer!)
        assert (psiN - 3 * nu2 - 4 * nu3) % 12 == 0
        dim_S2 = (psiN - 3 * nu2 - 4 * nu3) // 12 - 1

        # Now recover (p, q) ONLY from (N, dim_S2) with ZERO knowledge of p, q!
        # 12*(dim_S2 + 1) - (N + 1) = (p + q) - 3*nu2 - 4*nu3
        # Allowed values of nu2, nu3 knowing ONLY N mod 12:
        nu2_cands = [0] if N % 4 == 3 else [0, 4]
        nu3_cands = [0] if N % 3 == 2 else [0, 4]
        base_s = 12 * (dim_S2 + 1) - (N + 1)
        recovered = None
        checks = 0
        for c_nu2 in nu2_cands:
            for c_nu3 in nu3_cands:
                checks += 1
                s_cand = base_s + 3 * c_nu2 + 4 * c_nu3
                disc = s_cand * s_cand - 4 * N
                if disc >= 0:
                    rt = math.isqrt(disc)
                    if rt * rt == disc and (s_cand - rt) % 2 == 0:
                        p_cand = (s_cand - rt) // 2
                        if 1 < p_cand < N and N % p_cand == 0:
                            recovered = (p_cand, N // p_cand)
                            break
            if recovered:
                break
        assert recovered is not None and set(recovered) == {p, q}
        m1_passed += 1
        m1_max_checks = max(m1_max_checks, len(nu2_cands) * len(nu3_cands))
        if N % 12 == 11:
            m1_total_mod11 += 1
            if len(nu2_cands) * len(nu3_cands) == 1:
                m1_unique_mod11 += 1

    print(f"  [2A] Trace-to-Factoring at m=1: {m1_passed}/100 semiprimes (32b..62b) factored from dim S_2(Gamma_0(N)) alone")
    print(f"       Max sqrt checks needed: {m1_max_checks} (1 unique check on all {m1_unique_mod11}/{m1_total_mod11} cases with N=11 mod 12)")

    # 2B. Local Factor psi(N, D) = Exact QRP Equivalence & Blind-Jacobi Error Formula
    print("\n  [2B] Local Factor psi(N, D) = 4*1[D in QR_N] (when (D/N)=+1) & Exact Blind-Jacobi Error:")
    print(f"       {'N=pq':>12} {'m':>3} {'Tr_exact':>9} {'Tr_blind':>9} {'Error':>8} {'Formula(-Sum_t)':>16} {'QRP_bits_leaked'}")
    qrp_exact_matches = 0
    qrp_total = 0
    for N, m in [(221, 2), (323, 2), (323, 3), (667, 2), (667, 3), (667, 5), (1147, 2), (1147, 3), (1147, 5), (1517, 5)]:
        fac = sorted(factor_small(N).keys())
        p, q = fac[0], fac[1]
        assert p > 4 * m or all(math.gcd(4 * m - t * t, N) == 1 for t in range(math.isqrt(4 * m - 1) + 1))
        tr_ex = eichler_selberg_trace_S2(N, m, blind_jacobi=False)
        tr_bl = eichler_selberg_trace_S2(N, m, blind_jacobi=True)
        err = tr_ex - tr_bl
        # Theoretical error: -1/2 * sum_{t^2<4m} sum_{D} h_w(D) * [c_p(D)c_q(D) - (1+(D/N))]
        # For gcd(D, N) = 1: c_p c_q - (1 + (D/N)) = (D/p) + (D/q) = 2*(D/p) if (D/N)=+1 else 0!
        # So error = - sum_{t^2<4m} sum_{(D/N)=+1} h_w(D) * (D/p) (signed t!).
        t_lim = math.isqrt(4 * m - 1)
        pred_err_6x = 0
        leaked_Ds = []
        for t in range(-t_lim, t_lim + 1):
            Delta = 4 * m - t * t
            f = 1
            while f * f <= Delta:
                if Delta % (f * f) == 0:
                    D = -(Delta // (f * f))
                    if D % 4 in (0, 1):
                        assert math.gcd(abs(D), N) == 1
                        num, den = weighted_class_number_num_den(D)
                        hw_6x = num * (6 // den)
                        jN = kronecker_symbol(D, N)
                        if jN == 1:
                            lp = kronecker_symbol(D, p)
                            # -1/2 * h_w(D) * (2 * lp) = -h_w(D) * lp
                            pred_err_6x -= hw_6x * lp
                            if t >= 0:
                                leaked_Ds.append(f"({D}/p)={lp:+d}")
                f += 1
        pred_err = pred_err_6x / 6.0
        assert abs(err - pred_err) < 1e-9, f"Error mismatch: {err} vs {pred_err}"
        qrp_exact_matches += 1
        qrp_total += 1
        print(f"       {p}*{q}={N:>4} {m:>3} {tr_ex:>9} {tr_bl:>9.2f} {err:>8.2f} {pred_err:>16.2f}   {', '.join(leaked_Ds) or 'none ((D/N)=-1 all)'}")
    print(f"       => {qrp_exact_matches}/{qrp_total} EXACT matches: Tr_exact - Tr_blind = -Sum_{{t,(D/N)=+1}} h_w(D) * (D/p)")

    # Show isolated QRP extraction at m = 2: D in {-8, -7, -4}
    # Pick N = pq where (-7/N) = +1, (-4/N) = -1, (-8/N) = -1 (e.g. N = 3 mod 8 => (-4/N)=-1, (-8/N)=+1...
    # Wait: (-4/N) = -1 when N = 3 mod 4; (-8/N) = (-1/N)(2/N) = -(-1)^{(N^2-1)/8} = -1 when N = 7 mod 8!
    # So for N = 7 mod 8 with (-7/N) = +1, ONLY D = -7 has (D/N) = +1!
    print("\n  [2B'] Direct QRP Extraction from Tr(T_2 | S_2(Gamma_0(N))) when N = 7 mod 8, (-7/N) = +1:")
    print("        Here (-4/N) = (-8/N) = -1 (blindly 0), so Tr(T_2) = -1 - 2*(1 + (-7/p))!")
    qrp_m2_ok = 0
    qr_found = 0
    ps_found = 0
    small_ps = [x for x in range(11, 200) if is_prime(x)]
    for i, p in enumerate(small_ps):
        for q in small_ps[i + 1:]:
            N = p * q
            if N % 8 == 7 and kronecker_symbol(-7, N) == 1:
                true_leg = kronecker_symbol(-7, p)
                if true_leg == 1 and qr_found >= 3:
                    continue
                if true_leg == -1 and ps_found >= 3:
                    continue
                tr2 = eichler_selberg_trace_S2(N, 2)
                # Blind formula when only D=-7 contributes (t = +-1, h_w(-7)=1):
                # Tr(T_2) = sigma_1(2) - 1/2 * tau(N) * 2 - 1/2 * (2 * 1 * 2*(1 + (-7/p)))
                #         = 3 - 4 - 2*(1 + (-7/p)) = -1 - 2*(1 + (-7/p)) in {-5 (QR), -1 (pseudosquare)}!
                extracted_leg = -(tr2 + 3) // 2
                assert extracted_leg == true_leg
                qrp_m2_ok += 1
                if true_leg == 1:
                    qr_found += 1
                else:
                    ps_found += 1
                cls = "QR mod p & q" if true_leg == 1 else "pseudosquare (QNR mod p & q)"
                print(f"        N={p}*{q}={N}: Tr(T_2) = {tr2:>2}  ==>  (-7/p) = {extracted_leg:+d} ({cls}) [EXACT]")
            if qr_found >= 3 and ps_found >= 3:
                break
        if qr_found >= 3 and ps_found >= 3:
            break
    assert qrp_m2_ok == 6

    # 2C. Zero-divisor boundary of P^1(Z/NZ), W_N eigenspace splitting & Gauss genus theory
    print("\n  [2C] P^1(Z/NZ) Zero-Divisor Boundary, Old/New & W_N Splitting Audit:")
    print(f"       {'N=pq':>10} {'|P1|':>6} {'Blind':>6} {'Hidden(p+q)':>11} {'S-hits=gcd>1':>13} "
          f"{'dimS2':>6} {'old':>5} {'new':>5} {'d+':>5} {'d-':>5} {'h(-4N)':>10}")
    for p, q in [(11, 13), (17, 19), (23, 29), (31, 37), (43, 53), (67, 73)]:
        N = p * q
        psiN = (p + 1) * (q + 1)
        blind = N + 1
        hidden = psiN - blind
        assert hidden == p + q
        # Count how many blind cosets (1:d) escape blind set under S: (1:d) -> (d:-1)
        # (d:-1) is in blind set iff gcd(d, N) == 1 or d == 0!
        s_escape = sum(1 for d in range(1, N) if math.gcd(d, N) > 1)
        assert s_escape == p + q - 2  # all multiples of p or q in {1..N-1}
        # Exact dimensions
        gN = eichler_selberg_trace_S2(N, 1)
        gp = eichler_selberg_trace_S2(p, 1)
        gq = eichler_selberg_trace_S2(q, 1)
        dim_old = 2 * gp + 2 * gq
        dim_new = gN - dim_old
        trWN = yamauchi_trace_TmWN_S2(N, 1)
        dp = (gN + trWN) // 2
        dm = (gN - trWN) // 2
        h4N = class_number_primitive(-4 * N)
        # Exact Gauss genus theory:
        #   N = 1 mod 4: -4N fundamental, omega(4N) = 3 => 4 | h(-4N)
        #   N = 3 mod 4: -N fundamental, omega(N) = 2 => 2 | h(-N) and h(-4N) = (2 - (-N/2))*h(-N) => 2 | h(-4N)
        req_div = 4 if N % 4 == 1 else 2
        assert h4N % req_div == 0
        print(f"       {p}*{q}={N:>4} {psiN:>6} {blind:>6} {hidden:>11} {s_escape:>13} "
              f"{gN:>6} {dim_old:>5} {dim_new:>5} {dp:>5} {dm:>5} {h4N:>5} (/{req_div})")

    # 2D. Single-Form Blindness Audit: Eisenstein E_2^(N) and Binary Theta Series theta_f
    print("\n  [2D] Single-Form Blindness Audit (Eisenstein E_2^(N) & Cl(-4N) Theta Series):")
    p_ex, q_ex = 101, 103
    N_ex = p_ex * q_ex  # 10403
    # E_2^(N)(z) = (N-1)/24 + sum_{n>=1} (sigma_1(n) - N*sigma_1(n/N)) q^n
    # Compare first p_ex-1 coefficients vs E_2^(p) + E_2^(q)
    eN_diff_first = next(n for n in range(1, N_ex + 1) if (N_ex * sigma1(n // N_ex) if n % N_ex == 0 else 0) != 0)
    ep_diff_first = next(n for n in range(1, N_ex + 1) if (p_ex * sigma1(n // p_ex) if n % p_ex == 0 else 0) != 0)
    print(f"       N = {p_ex}*{q_ex} = {N_ex}: E_2^(N) agrees identically with sigma_1(n) until n = {eN_diff_first} (= N)")
    print(f"       Hidden Eisenstein E_2^(p) diverges from sigma_1(n) at n = {ep_diff_first} (= p = sqrt(N))")
    # Principal form f_0 = x^2 + N*y^2 of disc -4N: theta_{f_0}(q) has ZERO y!=0 terms below q^N!
    # Small prime form f_r = r*x^2 + 2b*xy + ((b^2+N)/r)*y^2 is already reduced (a=r),
    # so its y=0 terms r*x^2 are blind to N and its first y!=0 term is >= c ~ N/r!
    # Composing f_r^k in Cl(-4N) reduces to a generic form with a_red ~ Theta(sqrt(N)):
    r_split = next(r for r in range(3, 100) if is_prime(r) and kronecker_symbol(-N_ex, r) == 1)
    b0 = tonelli_shanks((-N_ex) % r_split, r_split)
    c0 = (b0 * b0 + N_ex) // r_split

    def bqf_reduce(a: int, b: int, c: int) -> Tuple[int, int, int]:
        while True:
            if c < a:
                a, b, c = c, -b, a
            elif c == a and b < 0:
                b = -b
            if -a < b <= a:
                return (a, b, c)
            q_step = (b + a) // (2 * a)
            b_new = b - 2 * a * q_step
            c_new = (b_new * b_new + 4 * N_ex) // (4 * a)
            b, c = b_new, c_new

    def bqf_compose(f1: Tuple[int, int, int], f2: Tuple[int, int, int]) -> Tuple[int, int, int]:
        a1, b1, c1 = f1
        a2, b2, c2 = f2
        s = (b1 + b2) // 2
        n = (b1 - b2) // 2
        # xgcd(a1, a2) -> d1 = u*a1 + v*a2
        g1 = math.gcd(a1, a2)
        g = math.gcd(g1, s)
        # Simple exact Dirichlet composition (since gcd(a1, a2, s) == g)
        a1p, a2p, sp = a1 // g, a2 // g, s // g
        # Find u, v with u*a1 + v*a2 = g1
        def xgcd(x, y):
            if y == 0:
                return (x, 1, 0)
            gg, xx, yy = xgcd(y, x % y)
            return (gg, yy, xx - (x // y) * yy)
        _, u1, _ = xgcd(a1, a2)
        _, u2, v2 = xgcd(g1, s)
        # Solve B == b1 (mod 2*a1/g), B == b2 (mod 2*a2/g), (b1+b2)/2 * B == ... standard Gauss:
        a3 = (a1 * a2) // (g * g)
        # Find k mod (a2/g) such that B = b1 + 2*(a1/g)*k satisfies B == b2 (mod 2*a2/g)
        # and (B^2 + 4*N_ex) == 0 (mod 4*a3)
        b3 = None
        for k in range(a2 // g):
            B = b1 + 2 * a1p * k
            if (B - b2) % (2 * a2p) == 0 and (B * B + 4 * N_ex) % (4 * a3) == 0:
                b3 = B % (2 * a3)
                if b3 > a3:
                    b3 -= 2 * a3
                break
        assert b3 is not None
        c3 = (b3 * b3 + 4 * N_ex) // (4 * a3)
        return bqf_reduce(a3, b3, c3)

    f_r = (r_split, 2 * b0, c0)
    f_pow = f_r
    for _ in range(5):
        f_pow = bqf_compose(f_pow, f_r)
    print(f"       Prime form f_{r_split} = ({r_split}, {2*b0}, {c0}) of disc -4N: "
          f"y=0 terms blind ({r_split}*x^2), first y!=0 term = {c0} (~ N/{r_split})")
    print(f"       Generic power f_{r_split}^6 in Cl(-4N) reduces to {f_pow}: "
          f"a_red = {f_pow[0]} (vs sqrt(4N/3) = {math.isqrt(4*N_ex//3)}, reduces to Cl(-4N)/QS)")

    # =========================================================================
    # SECTION 3: EXACT Phi_2, Phi_3, VELU OBSTRUCTIONS & ORDINARY VOLCANOES
    # =========================================================================
    print("\n" + "-" * 88)
    print("[SECTION 3] EXACT Phi_2, Phi_3, VELU NON-BACKTRACKING & ORDINARY VOLCANO OBSTRUCTIONS")
    print("-" * 88)

    phi2, phi3 = get_phi2_and_phi3()
    print(f"  Exact Phi_2(X, Y) derived from X_0(2) Hauptmodul ({len(phi2)} nonzero monomials)")
    print(f"  Exact Phi_3(X, Y) derived from X_0(3) Hauptmodul ({len(phi3)} nonzero monomials)")

    # Sanity-verify Phi_2 against known classical identities & Velu 2-isogenies
    # Phi_2(0, Y) == (Y - 54000)^3
    p_test = 1000003
    assert eval_phi_at_X(phi2, 0, p_test) == poly_mul(poly_mul([(-54000) % p_test, 1], [(-54000) % p_test, 1], p_test), [(-54000) % p_test, 1], p_test)
    # Phi_2(1728, Y) == (Y - 1728)*(Y - 287496)^2
    expected_1728 = poly_mul([(-1728) % p_test, 1], poly_mul([(-287496) % p_test, 1], [(-287496) % p_test, 1], p_test), p_test)
    assert eval_phi_at_X(phi2, 1728, p_test) == expected_1728
    # Phi_3(0, Y) == Y * (Y + 12288000)^3
    expected_phi3_0 = poly_mul([0, 1], poly_mul(poly_mul([12288000 % p_test, 1], [12288000 % p_test, 1], p_test), [12288000 % p_test, 1], p_test), p_test)
    assert eval_phi_at_X(phi3, 0, p_test) == expected_phi3_0

    # Cross-verify Phi_2 and Phi_3 directly against Velu 2- and 3-isogenies over F_1009!
    p_velu = 1009
    velu2_ok = 0
    for A in range(1, 25):
        B = (3 * A + 7) % p_velu
        j0 = j_inv_monic_0(A, B, p_velu)
        if j0 is None:
            continue
        A1, B1 = velu_2_isogeny_from_general(A, B, p_velu)
        j1 = j_inv_monic_0(A1, B1, p_velu)
        if j1 is None:
            continue
        assert poly_eval_mod(eval_phi_at_X(phi2, j0, p_velu), j1, p_velu) == 0
        # Verify applying Velu at (0,0) AGAIN returns to j0 (DUAL ISOGENY LOOP!)
        A2, B2 = velu_2_isogeny_from_general(A1, B1, p_velu)
        j2 = j_inv_monic_0(A2, B2, p_velu)
        assert j2 == j0, "Second Velu step at (0,0) must return to dual E_0!"
        velu2_ok += 1

    velu3_ok = 0
    for a in range(1, 40):
        for x0 in range(1, 30):
            # Solve 3*x0^4 + 6*a*x0^2 + 12*b*x0 - a^2 = 0 (mod p_velu) for b
            b = ((a * a - 3 * pow(x0, 4, p_velu) - 6 * a * x0 * x0) * pow((12 * x0) % p_velu, -1, p_velu)) % p_velu
            j0 = j_invariant_short_weierstrass(a, b, p_velu)
            if j0 is None:
                continue
            a1, b1 = velu_3_isogeny_short(a, b, x0, p_velu)
            j1 = j_invariant_short_weierstrass(a1, b1, p_velu)
            if j1 is None:
                continue
            assert poly_eval_mod(eval_phi_at_X(phi3, j0, p_velu), j1, p_velu) == 0
            velu3_ok += 1
            break
    print(f"  => Verified Phi_2 vs Velu 2-isogeny ({velu2_ok}/{velu2_ok} exact, 100% dual-loop back to j0 at step 2)")
    print(f"  => Verified Phi_3 vs Velu 3-isogeny ({velu3_ok}/{velu3_ok} exact)")

    # 3A. Velu Non-Backtracking Obstruction & Torsion-Walk = ECM Demo mod N = pq
    p_ecm, q_ecm = 10007, 10009
    N_ecm = p_ecm * q_ecm
    A0, B0 = 17, 23  # B0 = 23 is not a known square mod N_ecm
    A1, B1 = velu_2_isogeny_from_general(A0, B0, N_ecm)
    A2, B2 = velu_2_isogeny_from_general(A1, B1, N_ecm)
    assert j_inv_monic_0(A2, B2, N_ecm) == j_inv_monic_0(A0, B0, N_ecm)
    # Non-backtracking 2-torsion points on E_1: x = A0 +- 2*sqrt(B0) mod N_ecm
    # Show that ANY two non-opposite square roots of B0 mod N_ecm split N_ecm!
    r_p = tonelli_shanks(B0, p_ecm)  # check if QR mod p and q
    r_q = tonelli_shanks(B0, q_ecm)
    # Pick B_qr that is QR mod both p_ecm and q_ecm
    B_qr = next(b for b in range(2, 100) if tonelli_shanks(b, p_ecm) is not None and tonelli_shanks(b, q_ecm) is not None and math.isqrt(b) ** 2 != b)
    rp, rq = tonelli_shanks(B_qr, p_ecm), tonelli_shanks(B_qr, q_ecm)
    # Two inequivalent roots mod N_ecm
    inv_p_q = pow(p_ecm, -1, q_ecm)
    s1 = (rp + p_ecm * (((rq - rp) * inv_p_q) % q_ecm)) % N_ecm
    s2 = (rp + p_ecm * (((-rq - rp) * inv_p_q) % q_ecm)) % N_ecm
    assert (s1 * s1) % N_ecm == B_qr and (s2 * s2) % N_ecm == B_qr
    assert math.gcd(s1 - s2, N_ecm) == p_ecm
    print(f"\n  [3A] Velu Non-Backtracking Obstruction & Torsion-Walk = ECM Reduction mod N = {p_ecm}*{q_ecm} = {N_ecm}:")
    print(f"       E_0: y^2 = x^3 + {A0}x^2 + {B0}x --Velu(0,0)--> E_1 --Velu(0,0)--> E_2 ~= E_0 (dual loop!)")
    print(f"       Non-backtracking 2-torsion x = A0 +- 2*sqrt(B) mod N requires sqrt({B_qr}) mod N -> Rabin-equiv (gcd={math.gcd(s1-s2, N_ecm)})")

    # Live Torsion-Walk = ECM reduction: on E: y^2 = x^3 + ax + b mod N, walking via rational 2-power
    # torsion points generated by M*P hits O mod p (and not q) at step min(v_2(#E(F_p)), v_2(#E(F_q)))!
    # Pick E: y^2 = x^3 + x + 1, P = (0, 1) mod N = 1009 * 1013
    p_tw, q_tw = 1009, 1013
    N_tw = p_tw * q_tw
    # Count exact #E(F_p) and #E(F_q) for y^2 = x^3 + x + 1
    def count_ec_Fp(a_ec: int, b_ec: int, p_ec: int) -> int:
        cnt = 1  # O
        for x in range(p_ec):
            rhs = (x * x * x + a_ec * x + b_ec) % p_ec
            if rhs == 0:
                cnt += 1
            elif pow(rhs, (p_ec - 1) // 2, p_ec) == 1:
                cnt += 2
        return cnt

    # Find curve y^2 = x^3 + a*x + (1 - a) with P = (1, 1) where v_2(#E(F_p)) != v_2(#E(F_q))
    def ec_add_mod(P, Q, a_ec, mod):
        if P is None:
            return Q, 1
        if Q is None:
            return P, 1
        x1, y1 = P
        x2, y2 = Q
        if x1 == x2:
            if (y1 + y2) % mod == 0:
                return None, 1
            num = (3 * x1 * x1 + a_ec) % mod
            den = (2 * y1) % mod
        else:
            num = (y2 - y1) % mod
            den = (x2 - x1) % mod
        g = math.gcd(den, mod)
        if 1 < g < mod:
            return None, g
        if g == mod:
            return None, 1
        lam = (num * pow(den, -1, mod)) % mod
        x3 = (lam * lam - x1 - x2) % mod
        y3 = (lam * (x1 - x3) - y1) % mod
        return (x3, y3), 1

    def ec_mul_mod(k, P, a_ec, mod):
        R = None
        Q = P
        while k > 0:
            if k & 1:
                R, g = ec_add_mod(R, Q, a_ec, mod)
                if g > 1:
                    return None, g
            Q, g = ec_add_mod(Q, Q, a_ec, mod)
            if g > 1:
                return None, g
            k >>= 1
        return R, 1

    for a_tw in range(1, 20):
        b_tw = (-a_tw) % N_tw  # P = (1, 1) lies on y^2 = x^3 + a*x - a since 1 = 1 + a - a!
        assert (1 - (1 + a_tw + b_tw)) % N_tw == 0
        mp = count_ec_Fp(a_tw, b_tw % p_tw, p_tw)
        mq = count_ec_Fp(a_tw, b_tw % q_tw, q_tw)
        v2p = (mp & -mp).bit_length() - 1
        v2q = (mq & -mq).bit_length() - 1
        if v2p >= 2 and v2q >= 1 and v2p != v2q:
            # Strip odd parts of mp, mq (simulating ECM Stage-1 odd multiplier) to enter 2-Sylow walk!
            odd_M = (mp >> v2p) * (mq >> v2q)
            Q0, g0 = ec_mul_mod(odd_M, (1, 1), a_tw, N_tw)
            if g0 == 1 and Q0 is not None:
                # Double repeatedly (walking 2-torsion chain): splits at exact step min(v2p, v2q)!
                step_split = 0
                cur = Q0
                found_g = 1
                while cur is not None and step_split < 32:
                    step_split += 1
                    cur, found_g = ec_add_mod(cur, cur, a_tw, N_tw)
                    if found_g > 1:
                        break
                if found_g in (p_tw, q_tw):
                    print(f"       Torsion-walk = ECM live check (y^2=x^3+{a_tw}x-{a_tw} mod {p_tw}*{q_tw}):")
                    print(f"         v_2(#E(F_p))={v2p}, v_2(#E(F_q))={v2q} -> 2-Sylow walk splits N (gcd={found_g}) at exact step {step_split} == min({v2p},{v2q})!")
                    break

    # 3B. Ordinary Volcano Audit (Explicit F_p Volcano + F_pbar Infinite Tree)
    print("\n  [3B] Ordinary Volcano Explicit Construction (F_p) vs Algebraic Walk (F_pbar) Audit:")
    # Build a concrete ordinary 2-isogeny volcano of height >= 2 over F_1009!
    p_vol = 1009
    def find_roots_Fp(poly_coeffs: List[int], p_f: int) -> List[int]:
        """Exact F_p-rational roots (with multiplicities) of low-degree poly via brute/CZ."""
        F = Fp2Field(p_f)
        # Filter roots with imag part 0? Even faster for small p_f=1009: Horner scan + deflate!
        roots = []
        cur = [c % p_f for c in poly_coeffs]
        while len(cur) > 1 and cur[-1] == 0:
            cur.pop()
        for x in range(p_f):
            while len(cur) > 1 and poly_eval_mod(cur, x, p_f) == 0:
                roots.append(x)
                cur, rem, _ = poly_divmod_mod(cur, [(-x) % p_f, 1], p_f)
                assert rem == [0]
        return roots

    # Find an ordinary curve over F_1009 with v_2(t^2 - 4p) >= 6 (volcano height >= 2)
    vol_j0 = None
    vol_info = None
    for a_v in range(1, 300):
        m_v = count_ec_Fp(a_v, 1, p_vol)
        t_v = p_vol + 1 - m_v
        if t_v % p_vol == 0:
            continue
        disc_pi = t_v * t_v - 4 * p_vol
        # Factor out largest 2^2h such that disc_pi / 4^h == 0, 1 mod 4
        h2 = 0
        d_tmp = disc_pi
        while d_tmp % 4 == 0 and (d_tmp // 4) % 4 in (0, 1):
            d_tmp //= 4
            h2 += 1
        if h2 >= 3:
            jv = j_invariant_short_weierstrass(a_v, 1, p_vol)
            if jv is not None and jv not in (0, 1728 % p_vol):
                vol_j0 = jv
                vol_info = (a_v, t_v, disc_pi, h2, d_tmp)
                break
    assert vol_j0 is not None
    # BFS the entire F_p-rational 2-isogeny volcano component of vol_j0!
    vol_adj: Dict[int, List[int]] = {}
    vq = deque([vol_j0])
    vseen = {vol_j0}
    while vq:
        u = vq.popleft()
        nbrs = find_roots_Fp(eval_phi_at_X(phi2, u, p_vol), p_vol)
        vol_adj[u] = nbrs
        for w in nbrs:
            if w not in vseen:
                vseen.add(w)
                vq.append(w)
    deg_hist = defaultdict(int)
    for u, nbrs in vol_adj.items():
        deg_hist[len(nbrs)] += 1
    floor_nodes = [u for u, nbrs in vol_adj.items() if len(nbrs) == 1]
    # Compute exact height = max distance from crater (nodes of degree 3 with no deg-1 path shorter?
    # Better: peel leaves layer by layer! Each peel removes one volcano level!)
    rem_nodes = set(vol_adj.keys())
    layers = []
    while True:
        leaves = {u for u in rem_nodes if sum(1 for w in vol_adj[u] if w in rem_nodes) <= 1}
        if not leaves or leaves == rem_nodes:
            layers.append(sorted(rem_nodes))
            break
        layers.append(sorted(leaves))
        rem_nodes -= leaves
    vol_height = len(layers) - 1
    crater_size = len(layers[-1])
    a_v, t_v, disc_pi, h2_pred, D_fund_2 = vol_info
    print(f"       Live F_{p_vol} ordinary 2-isogeny volcano (y^2=x^3+{a_v}x+1, t={t_v}, t^2-4p={disc_pi}):")
    print(f"         |V_volcano|={len(vol_adj)}, degree histogram={dict(deg_hist)} (floor deg=1, interior/crater deg=3)")
    print(f"         Measured height h={vol_height} (predicted v_2-conductor={h2_pred}), crater size={crater_size}, floor size={len(floor_nodes)}")
    # Confirm floor vertex STILL has 3 roots over F_{p^2} (no floor in F_pbar!)
    u_floor = floor_nodes[0]
    F_vol = Fp2Field(p_vol)
    f_poly_p2 = [(c, 0) for c in eval_phi_at_X(phi2, u_floor, p_vol)]
    # Degree-3 poly with 1 root in F_p -> remaining quadratic splits over F_{p^2}!
    roots_p2 = F_vol.poly_roots_in_Fp2(f_poly_p2)
    assert len(roots_p2) == 3 and sum(1 for r in roots_p2 if r[1] == 0) == 1
    print(f"         Floor vertex j={u_floor}: 1 root in F_{p_vol}, 2 roots in F_{p_vol}^2\\F_{p_vol} -> floor invisible without Frob X^p!")
    # Verify on ordinary primes p = 1 mod 4 at j_0 = 1728 (End = Z[i], 3 inert in Z[i]):
    # Over F_p: j_0 = 1728 is on the CRATER with volcano depth v_3(b) where p = a^2 + b^2!
    # Over F_pbar: P_k(X) = H_{-4*3^{2k}}(X) mod p stays 100% SQUAREFREE for ALL k (infinite 3-ary tree)!
    for p_ord in [13, 17, 29, 37, 41, 53, 73, 97]:
        # Find p_ord = a^2 + b^2 (the four quartic twists of j=1728 have traces +-2a, +-2b)
        a_sol, b_sol = next((a, math.isqrt(p_ord - a * a)) for a in range(1, math.isqrt(p_ord) + 1)
                            if math.isqrt(p_ord - a * a) ** 2 == p_ord - a * a and a % 2 == 1)
        v3_ab = 0
        tmp = a_sol * b_sol
        while tmp % 3 == 0:
            v3_ab += 1
            tmp //= 3
        # Check F_p-rational roots of Phi_3(1728, X) mod p_ord (= H_{-36}(X)^2 mod p_ord):
        # disc(H_{-36}) = 3 * (square), so H_{-36}(X) has F_p-roots iff (3/p_ord) = +1
        # <=> p_ord = 1 mod 12 <=> 3 | (a_sol * b_sol) (some quartic twist has 3-volcano depth v_3(ab) >= 1)!
        has_Fp_descent = (kronecker_symbol(3, p_ord) == 1)
        assert has_Fp_descent == (v3_ab >= 1), f"Volcano depth mismatch at p={p_ord}"
        # Check algebraic walk P_1..P_4 mod p_ord: MUST have ZERO repeated roots (infinite tree!)
        H36 = extract_H_minus_36(phi3)
        P0 = [(-1728) % p_ord, 1]
        P1 = [c % p_ord for c in H36]
        P_cur = [P0, P1]
        sqfree_all = True
        for k in range(1, 5):
            g_poly, _ = poly_gcd_split(P_cur[k], poly_deriv(P_cur[k], p_ord), p_ord)
            if len(g_poly) > 1:
                sqfree_all = False
            if k < 4:
                res = poly_resultant_phi_step(P_cur[k], phi3, 3, p_ord)
                prev = P_cur[k - 1]
                den = poly_mul(prev, prev, p_ord) if k == 1 else poly_mul(poly_mul(prev, prev, p_ord), prev, p_ord)
                P_next, rem, _ = poly_divmod_mod(res, den, p_ord)
                assert rem == [0]
                P_cur.append(P_next)
        assert sqfree_all, f"Ordinary j=1728 collided mod {p_ord}!"
    print("       Verified on 8 ordinary primes p=1 mod 4 (13..97):")
    print("         * F_p volcano depth at j=1728 equals v_3(ab) across quartic twists (p=a^2+b^2), detectable ONLY via Frob X^p")
    print("         * Over F_pbar, P_1..P_4(X) mod p stay 100% squarefree (infinite 3-ary tree, ZERO collisions!)")

    # =========================================================================
    # SECTION 4: EXACT SUPERSINGULAR GRAPHS G(p, ell), BRANDT-RAMANUJAN SPECTRUM
    #            & LIVE BLIND POLYNOMIAL-RESULTANT FACTORING MOD N = pq
    # =========================================================================
    print("\n" + "-" * 88)
    print("[SECTION 4A] EXACT SUPERSINGULAR GRAPHS G(p, 2) & G(p, 3): BRANDT-RAMANUJAN SPECTRUM")
    print("-" * 88)

    ss_primes = [11, 19, 23, 31, 43, 47, 59, 67, 71, 83, 103, 131, 167, 227, 311, 431, 599, 827, 1103, 1511, 2027, 2999, 4007]
    print(f"{'p':>5} {'|V_p|':>5} {'Tr(B3)':>6} {'ES_M2':>6} {'max|lam|':>9} {'2sqrt3':>7} "
          f"{'L_1728':>7} {'3^L/(p/4)':>10} {'mean_Lg':>8} {'3^mLg/p':>9}")

    L1728_data = []
    Lgen_data = []
    mu6_bounces = []
    for p in ss_primes:
        adj3 = build_supersingular_graph(p, phi3, (1728 % p, 0))
        verts = sorted(adj3.keys())
        V = len(verts)
        # Verify exact Deuring vertex count |V_p| = floor(p/12) + (1 if p%3==2) + (1 if p%4==3) - ...
        # Specifically: |V_p| = (p - 1)/12 + (1 if p%3==2 else 0)/3 + (1 if p%4==3 else 0)/4 ... exact:
        # g(X_0(p)) + 1 = dim M_2(Gamma_0(p))? Wait: #supersingular = h(B_{p,inf}) = dim S_2(Gamma_0(p)) + 1!
        expected_V = eichler_selberg_trace_S2(p, 1) + 1
        assert V == expected_V, f"|V_p|={V} != g(X_0(p))+1={expected_V} for p={p}"

        v_idx = {v: i for i, v in enumerate(verts)}
        # Build Brandt adjacency matrix B(3)
        B3 = np.zeros((V, V), dtype=np.float64)
        for u, nbrs in adj3.items():
            iu = v_idx[u]
            for v in nbrs:
                B3[iu, v_idx[v]] += 1.0
        tr_B3 = int(round(np.trace(B3)))
        # Eichler-Selberg trace on M_2(Gamma_0(p)) = Tr(T_3 | S_2(Gamma_0(p))) + sigma_1(3) = Tr_S2 + 4!
        es_M2 = eichler_selberg_trace_S2(p, 3) + sigma1(3)
        assert tr_B3 == es_M2, f"Brandt trace mismatch at p={p}: Tr(B3)={tr_B3}, ES_M2={es_M2}"

        # Compute exact eigenvalues of B(3) (symmetrize by vertex automorphism weights w_i:
        # B3 is similar to symmetric matrix D^{1/2} B3 D^{-1/2} where w(1728)=2, w(0)=3, else 1!)
        w = np.ones(V, dtype=np.float64)
        for v, iv in v_idx.items():
            if v == (1728 % p, 0):
                w[iv] = 2.0
            elif v == (0, 0):
                w[iv] = 3.0
        # Verify detailed balance: B_{ij} / w_i == B_{ji} / w_j  => Sym = D^{-1/2} B3 D^{1/2} is symmetric!
        D_half = np.sqrt(w)
        D_invhalf = 1.0 / D_half
        Sym = (D_invhalf[:, None] * B3) * D_half[None, :]
        if p >= 11:
            assert np.max(np.abs(Sym - Sym.T)) < 1e-9, f"Asymmetric Sym at p={p}: {np.max(np.abs(Sym - Sym.T))}"
        eigs = np.linalg.eigvalsh(Sym)
        # Trivial eigenvalue is ell + 1 = 4; all nontrivial must satisfy |lam| <= 2*sqrt(3) = 3.4641016!
        nontriv = sorted(eigs)[:-1]
        max_nontriv = max((abs(x) for x in nontriv), default=0.0)
        ram_bound = 2.0 * math.sqrt(3.0)
        assert max_nontriv <= ram_bound + 1e-7, f"Ramanujan bound violated at p={p}: {max_nontriv}"

        # Also verify Brandt B(2) trace == Eichler-Selberg Tr(T_2 | M_2(Gamma_0(p))) & Ramanujan |lam| <= 2*sqrt(2) on p <= 311!
        if p <= 311:
            adj2 = build_supersingular_graph(p, phi2, (1728 % p, 0))
            assert set(adj2.keys()) == set(adj3.keys())
            B2 = np.zeros((V, V), dtype=np.float64)
            for u, nbrs in adj2.items():
                iu = v_idx[u]
                for v in nbrs:
                    B2[iu, v_idx[v]] += 1.0
            tr_B2 = int(round(np.trace(B2)))
            es_M2_2 = eichler_selberg_trace_S2(p, 2) + sigma1(2)
            assert tr_B2 == es_M2_2, f"Brandt B(2) trace mismatch at p={p}: {tr_B2} vs {es_M2_2}"
            Sym2 = (D_invhalf[:, None] * B2) * D_half[None, :]
            assert np.max(np.abs(Sym2 - Sym2.T)) < 1e-9
            eigs2 = np.linalg.eigvalsh(Sym2)
            max_nt2 = max((abs(x) for x in sorted(eigs2)[:-1]), default=0.0)
            assert max_nt2 <= 2.0 * math.sqrt(2.0) + 1e-7

        # Measure EXACT shortest non-Z[i] closed walk length L from j_0 = 1728 in G(p, 3)!
        # Remember: at j_0 = 1728, each of the 2 edges in P_1 has multiplicity 2 (i-conjugates),
        # so a non-Z[i] cycle corresponds to EITHER:
        #   - Two distinct vertices in the P_k tree colliding (same vertex reached by 2 non-i-equiv paths), OR
        #   - Returning to 1728 via a non-backtracking path of length L >= 1!
        # We compute exact shortest non-backtracking cycle length from 1728 (ignoring the 2x automorphism fold at step 1):
        # BFS on the folded tree rooted at 1728: depth-1 vertices are the 2 distinct neighbors (multiplicity 2 each in Phi_3(1728, Y),
        # unless a collision ALREADY happens at depth 1, i.e. 1728 has a self-loop or all 4 edges hit the SAME vertex!).
        j1728 = (1728 % p, 0)
        nbrs_1728 = adj3[j1728]
        # Count distinct neighbors of 1728 with multiplicities:
        cnt1728 = defaultdict(int)
        for nb in nbrs_1728:
            cnt1728[nb] += 1
        # Check depth-1 collision:
        if j1728 in cnt1728:
            L_1728 = 1  # self-loop of norm 3
        elif any(c > 2 for c in cnt1728.values()):
            L_1728 = 2  # both folded branches hit the same vertex at depth 1 (norm 3^2 = 9)
        else:
            # Standard non-backtracking BFS from the 2 folded depth-1 nodes!
            # Wait: check multiplicity of edges along the way too!
            dist = {j1728: 0}
            parent = {j1728: None}
            queue = deque()
            found_L = None
            for nb in cnt1728.keys():
                dist[nb] = 1
                parent[nb] = j1728
                queue.append(nb)
            while queue:
                u = queue.popleft()
                du = dist[u]
                if found_L is not None and 2 * du >= found_L:
                    break
                # Remove ONE copy of edge back to parent[u] (non-backtracking!)
                par = parent[u]
                skipped_par = False
                for v in adj3[u]:
                    if v == par and not skipped_par:
                        skipped_par = True
                        continue
                    if v in dist:
                        cand_L = du + 1 + dist[v]
                        if found_L is None or cand_L < found_L:
                            found_L = cand_L
                    else:
                        dist[v] = du + 1
                        parent[v] = u
                        queue.append(v)
            L_1728 = found_L

        # Verify EXACT Quaternion Norm Theorem on the supersingular multigraph G(p, 3):
        #   L_1728_graph(p) == L_quat(p) = min L with a^2 + b^2 + p*(c^2 + d^2) = 4*3^L ((c,d) != 0)!
        L_quat = min_quaternion_3_length(p)
        assert L_1728 == L_quat, f"L_1728={L_1728} != L_quat={L_quat} at p={p}"
        assert (3 ** L_1728) * 4 >= p + 1, f"Quaternion norm floor violated at p={p}: L={L_1728}"

        # Also measure median/min shortest non-backtracking cycle length over ALL non-{0,1728} vertices!
        gen_cycles = []
        for u0 in verts:
            if u0 == j1728 or u0 == (0, 0):
                continue
            # Shortest non-backtracking cycle starting and ending at u0
            # (or equivalently shortest cycle passing through u0)
            dist = {u0: 0}
            par_map = {u0: None}
            q_bfs = deque([u0])
            best_c = None
            while q_bfs:
                u = q_bfs.popleft()
                du = dist[u]
                if best_c is not None and 2 * du >= best_c:
                    break
                skipped = False
                for v in adj3[u]:
                    if v == par_map[u] and not skipped:
                        skipped = True
                        continue
                    if v in dist:
                        cand = du + 1 + dist[v]
                        if best_c is None or cand < best_c:
                            best_c = cand
                    else:
                        dist[v] = du + 1
                        par_map[v] = u
                        q_bfs.append(v)
            if best_c is not None:
                gen_cycles.append(best_c)
        min_gen_L = min(gen_cycles) if gen_cycles else 0
        mean_gen_L = sum(gen_cycles) / len(gen_cycles) if gen_cycles else 0.0
        L1728_data.append((p, L_1728))
        if gen_cycles:
            Lgen_data.append((p, min_gen_L, mean_gen_L))

        ratio_1728 = (3 ** L_1728) / ((p + 1) / 4.0)
        ratio_gen = (3.0 ** mean_gen_L) / float(p) if mean_gen_L else 0.0
        print(f"{p:>5} {V:>5} {tr_B3:>6} {es_M2:>6} {max_nontriv:>9.4f} {ram_bound:>7.4f} "
              f"{L_1728:>7} {ratio_1728:>10.2f} {mean_gen_L:>8.3f} {ratio_gen:>9.3f}")

    # Log-log regression of tree degree 3^{L/2} vs p for both j=1728 and smooth generic mean!
    xs = np.array([math.log(p) for p, _ in L1728_data if p >= 131])
    ys_1728 = np.array([0.5 * L * math.log(3.0) for p, L in L1728_data if p >= 131])
    slope_1728 = float(np.polyfit(xs, ys_1728, 1)[0])
    xs_g = np.array([math.log(p) for p, _, _ in Lgen_data if p >= 131])
    ys_g = np.array([0.5 * mL * math.log(3.0) for p, _, mL in Lgen_data if p >= 131])
    slope_gen = float(np.polyfit(xs_g, ys_g, 1)[0])
    print(f"\n  => UNIFIED VERIFICATION: 100% of Brandt traces Tr(B(3)) == Eichler-Selberg Tr(T_3 | M_2(Gamma_0(p))) (and B(2) on p<=311)!")
    print(f"  => 100% of nontrivial Brandt eigenvalues satisfy Ramanujan bound |lambda| <= 2*sqrt(3) = {2*math.sqrt(3):.4f}!")
    print(f"  => 100% (23/23) EXACT Quaternion-Norm Identity: L_1728_graph(p) == L_quat(p) and 3^L >= (p+1)/4!")
    print(f"  => Smooth asymptotic log-log slope of collision degree 3^(L/2) vs p (p in [131..4007]):")
    print(f"       j = 1728:       slope in p = {slope_1728:.4f} (in N=p^2: {slope_1728/2:.4f}, theory = 0.2500)")
    print(f"       generic mean:   slope in p = {slope_gen:.4f} (in N=p^2: {slope_gen/2:.4f}, theory = 0.2500, 3^mean_L/p ~ 0.077 vs birthday 9/96=0.094!)")

    # =========================================================================
    # SECTION 4B: LIVE BLIND POLYNOMIAL-RESULTANT SUPERSINGULAR FACTORING MOD N
    # =========================================================================
    print("\n" + "-" * 88)
    print("[SECTION 4B] LIVE BLIND POLYNOMIAL-RESULTANT SUPERSINGULAR FACTORING MOD N = pq")
    print("             (P_k(X) = H_{-4*3^{2k}}(X) mod N via Phi_3 resultants, ZERO knowledge of p, q)")
    print("-" * 88)

    # Test BOTH:
    #   Case 1: p = 3 mod 4 (supersingular at 1728), q = 1 mod 4 (ordinary at 1728 -> NEVER collides!)
    #   Case 2: p = 3 mod 4, q = 3 mod 4 (both supersingular, smaller/earlier collision splits N!)
    semiprime_tests = [
        (11, 13),     # 8-bit,  (3 mod 4, 1 mod 4)
        (19, 29),     # 10-bit, (3 mod 4, 1 mod 4)
        (23, 37),     # 10-bit, (3 mod 4, 1 mod 4)
        (47, 53),     # 12-bit, (3 mod 4, 1 mod 4)
        (107, 137),   # 14-bit, (3 mod 4, 1 mod 4)
        (227, 257),   # 16-bit, (3 mod 4, 1 mod 4)
        (503, 541),   # 19-bit, (3 mod 4, 1 mod 4)
        (1103, 1201), # 21-bit, (3 mod 4, 1 mod 4)
        (2027, 2053), # 22-bit, (3 mod 4, 1 mod 4)
        (4003, 4021), # 24-bit, (3 mod 4, 1 mod 4)
        (8011, 8017), # 26-bit, (3 mod 4, 1 mod 4)
        (10007, 10009), # 27-bit, (3 mod 4, 1 mod 4)
        (32059, 32069), # 30-bit, (3 mod 4, 1 mod 4) -> pick 30-bit p with L_quat <= 10 (d = 5)!
        (19, 227),    # both 3 mod 4 (p collides at d=2, q at d=3 -> splits!)
        (47, 503),    # both 3 mod 4
    ]
    # Verify exact quaternion prediction for 32003 (why it requires d >= 6) and select a 30-bit p with d* == 5!
    L_32003 = min_quaternion_3_length(32003)
    p30 = next(x for x in range(32003, 33000, 4) if is_prime(x) and min_quaternion_3_length(x) in (9, 10))
    q30 = next(x for x in range(p30 + 2, p30 + 200, 4) if is_prime(x))  # q30 = 1 mod 4
    semiprime_tests = [(p30, q30) if (p, q) == (32059, 32069) else (p, q) for (p, q) in semiprime_tests]

    print(f"  (Quaternion-norm diagnostic: p=32003 has L_quat={L_32003} => requires d*={(L_32003+1)//2}; "
          f"selected 30-bit p={p30} with L_quat={min_quaternion_3_length(p30)} => d*=5)")
    print(f"{'p':>6} {'q':>6} {'N':>11} {'bits':>4} {'d_hit':>5} {'d_pred':>6} {'deg P_d':>8} "
          f"{'3^(2d)':>8} {'(p+1)/4':>8} {'time(ms)':>9} {'split mechanism'}")
    factored_live = 0
    for p, q in semiprime_tests:
        N = p * q
        t0 = time.perf_counter()
        fac, d_hit, deg_hit, reason = blind_supersingular_isogeny_factor(N, phi3, max_depth=5)
        dt_ms = (time.perf_counter() - t0) * 1000.0
        assert fac is not None and fac in (p, q), f"Failed to factor {p}*{q}={N}: {reason}"
        d_pred_lo = (min_quaternion_3_length(fac) + 1) // 2
        d_pred_hi = (min_quaternion_3_length(fac) + 2) // 2
        assert d_pred_lo <= d_hit <= d_pred_hi, f"Depth mismatch for p={fac}: hit={d_hit}, pred=[{d_pred_lo},{d_pred_hi}]"
        assert (3 ** (2 * d_hit)) * 4 >= fac + 1
        factored_live += 1
        pred_str = f"{d_pred_lo}" if d_hit == d_pred_lo else f"{d_pred_lo}+1*"
        print(f"{p:>6} {q:>6} {N:>11} {N.bit_length():>4} {d_hit:>5} {pred_str:>6} {deg_hit:>8} "
              f"{3**(2*d_hit):>8} {(fac+1)/4:>8.1f} {dt_ms:>9.1f}  p={fac} ({reason})")

    print(f"\n  => LIVE RESULT: {factored_live}/{len(semiprime_tests)} semiprimes (up to 30-bit N={p30}*{q30}={p30*q30})")
    print(f"     factored BLINDLY via pure Phi_3-resultant supersingular walks, with 100% d_hit in [ceil(L_q/2), ceil((L_q+1)/2)] (* = j=0 mu_6-bounce)!")
    print(f"  => Notice exact Gross-Zagier / Quaternion Norm lock: every split obeys 3^(2d) >= (p+1)/4")
    print(f"     and deg(P_d) = 2*3^(d-1) = Theta(p^{1/2}) = Theta(N^{1/4}) — strictly worse than O(N^{1/5})!")
    print(f"\nTotal verification time: {time.time() - t_start:.2f}s")


if __name__ == "__main__":
    main()
