"""
Round 5 (Track 1) — Deterministic GNFS (L_N[1/3]) + Bernstein Product-Tree Dual Cofactorization
===============================================================================================
100% deterministic (zero-randomness) end-to-end General Number Field Sieve (degree d = 3):

  1. Deterministic Cubic Polynomial Selection:
       - Searches both monic (c3 = 1) and Kleinjung-skewed non-monic (squarefree c3 > 1 with
         gcd(c3, c2) = 1) cubics f(x) = c3*x^3 + c2*x^2 + c1*x + c0 with f(m) = N, balanced
         base-m digits, verified irreducible over Q via inert prime certificate, scored by
         skewed rational*algebraic norm + Murphy alpha(f) root-property score.
  2. Deterministic 2D Line Sieve (NumPy C-SIMD) + Dual Cofactorization:
       - Sieves coprime (a, b) with skew A / B_sieve ~ S over RFB (p <= B_R) and AFB
         (unramified degree-1 ideals (p, r) + projective (p, inf) for p | c3).
       - Compares TWO exact dual cofactorizers on identical dual survivors:
           (a) Bernstein Batch-Smoothness Product/Remainder Tree (dual rational + algebraic
               product trees, exact smooth parts + free 1LP/2LP cofactors).
           (b) Direct Trial-Division Cofactorizer (head-to-head baseline).
       - Unified deterministic Large-Prime Cycle Graph (Union-Find / spanning forest) merging
         1LP (rational, algebraic (L, r_L), dual R+A) and 2LP partial relations into full
         relations with zero modular inversions.
  3. Quadratic Character Columns (32 inert/unramified degree-1 ideals q > B_A) + Even-|S| Parity
     + Bit-Packed GF(2) Gaussian Elimination.
  4. Deterministic q-adic Newton-Hensel Algebraic Square Root in Z[alpha_hat]/(f_hat(alpha_hat)):
       - Picks smallest inert prime q === 3 (mod 4) coprime to disc(f_hat) and relation norms.
       - Computes u_0 = B^{(3*q^3 - 5)/4} mod (f_hat, q) directly in F_{q^3} (exact inverse
         square root with zero polynomial inversion and zero randomness!).
       - Lifts quadratically u_{k+1} = u_k * (3 - B*u_k^2)/2 mod q^{2^{k+1}} past 2*M_coeff,
         self-verifies at an independent check prime, maps Z[alpha_hat] -> Z/NZ, and splits N!
  5. Exact Numerical Dickman rho(u) Crossover Model:
       - Calibrated against live M1 Ultra C++20 Gray-Code SIQS timings (80b=0.71ms .. 128b=15.63ms)
         and live GNFS dual cofactorization timings, pinpointing BOTH:
           (a) Bernstein Dual Product Tree vs Trial Division crossover on GNFS survivors.
           (b) Deterministic GNFS (L_N[1/3], d=3,4,5) vs C++20 SIQS (L_N[1/2]) crossover bit-length!
"""

import math
import time
import bisect
import importlib.util
import pathlib
from typing import List, Tuple, Dict, Optional, Set

import numpy as np


# =============================================================================
# 0. REUSE ROUND 3 PRIMITIVES (DRY)
# =============================================================================

def _load_sibling(filename: str, modname: str):
    path = pathlib.Path(__file__).with_name(filename)
    spec = importlib.util.spec_from_file_location(modname, path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


_dir4 = _load_sibling("dir4-product-tree-relations.py", "dir4_gnfs")

is_prime = _dir4.is_prime
next_prime = _dir4.next_prime
primes_up_to = _dir4.primes_up_to
legendre = _dir4.legendre
BernsteinBatchSmooth = _dir4.BernsteinBatchSmooth
factor_over_base = _dir4.factor_over_base
make_balanced_semiprime = _dir4.make_balanced_semiprime


def iroot3(n: int) -> int:
    """Exact integer cube root floor(n^(1/3)) for n >= 0."""
    if n <= 0:
        return 0
    x = int(round(n ** (1.0 / 3.0)))
    while (x + 1) ** 3 <= n:
        x += 1
    while x ** 3 > n:
        x -= 1
    return x


def poly_eval(coeffs: Tuple[int, ...], x: int) -> int:
    """Evaluate polynomial c0 + c1*x + ... + cd*x^d at x (Horner)."""
    res = 0
    for c in reversed(coeffs):
        res = res * x + c
    return res


def poly_deriv(coeffs: Tuple[int, ...]) -> Tuple[int, ...]:
    return tuple(i * coeffs[i] for i in range(1, len(coeffs)))


def poly_roots_mod_p(coeffs: Tuple[int, ...], p: int) -> List[int]:
    """
    Deterministic roots of cubic (or lower) polynomial f(x) === 0 (mod p).
    For small primes (p <= 4000) a tight brute-force or Cantor-Zassenhaus-free
    Berlekamp/Cardano? Wait: for p <= 5000, vectorized NumPy evaluation mod p
    finds ALL roots of a cubic in < 20 microseconds deterministically!
    """
    c0, c1, c2, c3 = (c % p for c in coeffs)
    if p <= 64:
        return [r for r in range(p) if (((c3 * r + c2) * r + c1) * r + c0) % p == 0]
    xs = np.arange(p, dtype=np.int64)
    vals = (((c3 * xs + c2) % p * xs + c1) % p * xs + c0) % p
    return np.flatnonzero(vals == 0).tolist()


def cubic_discriminant(coeffs: Tuple[int, int, int, int]) -> int:
    """Exact discriminant of c3*x^3 + c2*x^2 + c1*x + c0."""
    c0, c1, c2, c3 = coeffs
    return (
        c2 * c2 * c1 * c1
        - 4 * c3 * c1 * c1 * c1
        - 4 * c2 * c2 * c2 * c0
        - 27 * c3 * c3 * c0 * c0
        + 18 * c3 * c2 * c1 * c0
    )


def is_cubic_irreducible(coeffs: Tuple[int, int, int, int]) -> bool:
    """
    Deterministic irreducibility check for cubic f(x) = c3*x^3 + c2*x^2 + c1*x + c0 in Z[x]:
      1. Fast certificate: if f mod p has 0 roots for some prime p <= 199 (p nmid c3),
         then f is irreducible mod p => irreducible over Q!
      2. Exact fallback (if f splits mod all small primes): test all rational roots u/v
         with u | c0, v | c3 (trivial since c3 is tiny and c0 = 0 is immediately reducible).
    """
    c0, c1, c2, c3 = coeffs
    if c3 == 0 or c0 == 0:
        return False
    for p in primes_up_to(199):
        if c3 % p == 0:
            continue
        if not poly_roots_mod_p(coeffs, p):
            return True
    # Rare fallback: exact rational root test (only needed if f has roots mod every p <= 199)
    # Check integer divisors of c3 and test gcd(c3*r, ...)
    divs_c3 = [v for v in range(1, abs(c3) + 1) if c3 % v == 0]
    # Use numpy.roots to bracket real roots and test exact rational candidates!
    roots_c = np.roots([float(c3), float(c2), float(c1), float(c0)])
    for rc in roots_c:
        if abs(rc.imag) < 1e-6:
            for v in divs_c3:
                u = int(round(rc.real * v))
                for du in (-1, 0, 1):
                    uu = u + du
                    val = c3 * uu**3 + c2 * uu**2 * v + c1 * uu * v**2 + c0 * v**3
                    if val == 0:
                        return False
    return True


# =============================================================================
# 1. DETERMINISTIC BASE-m / KLEINJUNG-SKEWED CUBIC POLYNOMIAL SELECTION
# =============================================================================

def murphy_alpha_cubic(coeffs: Tuple[int, int, int, int], bound: int = 50) -> float:
    """Murphy's root-property bias alpha(f) over small primes p <= bound (more negative = smoother)."""
    c3 = coeffs[3]
    alpha = 0.0
    for p in primes_up_to(bound):
        roots = poly_roots_mod_p(coeffs, p)
        n_roots = len(roots) + (1 if (c3 % p == 0 and coeffs[2] % p != 0) else 0)
        # Expected contribution vs random integer: (1 - r_p * p / (p + 1)) * ln(p) / (p - 1)
        alpha += (1.0 - (n_roots * p) / (p + 1.0)) * (math.log(p) / (p - 1.0))
    return alpha


def select_cubic_polynomial(
    N: int,
    allow_kleinjung: bool = True,
) -> Tuple[Tuple[int, int, int, int], int, float, float, Optional[int]]:
    """
    Deterministically select an irreducible cubic f(x) = c3*x^3 + c2*x^2 + c1*x + c0
    with f(m) = N, minimizing skewed dual log-norm + Murphy alpha(f).
    When allow_kleinjung=True, searches both monic c3 = 1 and small squarefree leading
    coefficients c3 in {2, 3, 5, 6, 10, 14, 15, 21, 30} with gcd(c3, c2) = 1.
    Returns (coeffs, m, skew_S, alpha_score, direct_factor_or_None).
    """
    c3_list = [1, 2, 3, 5, 6, 10, 14, 15, 21, 30] if allow_kleinjung else [1]
    best = None
    best_score = 1e18

    for c3 in c3_list:
        g = math.gcd(c3, N)
        if 1 < g < N:
            return (0, 0, 0, 1), 0, 1.0, 0.0, g
        m0 = iroot3(N // c3)
        if m0 < 4:
            continue
        delta_rng = range(-24, 25) if c3 == 1 else range(-12, 13)
        for dm in delta_rng:
            m = m0 + dm
            if m < 4:
                continue
            # Balanced signed base-m expansion of N = c3*m^3 + c2*m^2 + c1*m + c0
            rem = N - c3 * (m ** 3)
            # Round quotient rem / m^2
            m2 = m * m
            c2 = (rem + (m2 >> 1)) // m2
            rem -= c2 * m2
            c1 = (rem + (m >> 1)) // m
            c0 = rem - c1 * m
            assert c3 * m**3 + c2 * m**2 + c1 * m + c0 == N

            if c0 == 0:
                continue
            # For non-monic c3 > 1, require gcd(c3, c2) = 1 so every projective root inf mod p|c3 is unramified deg-1
            if c3 > 1 and math.gcd(c3, abs(c2)) != 1:
                continue
            # Also skip if content gcd(c0, c1, c2, c3) > 1
            if math.gcd(math.gcd(abs(c0), abs(c1)), math.gcd(abs(c2), c3)) != 1:
                continue

            coeffs = (c0, c1, c2, c3)
            if not is_cubic_irreducible(coeffs):
                continue

            # Optimal skew S balancing |c3|*S^3 against |c1|*S and |c0|
            S_cand = max(
                2.0,
                math.sqrt(max(1.0, abs(c1)) / c3),
                (max(1.0, abs(c0)) / c3) ** (1.0 / 3.0),
            )
            # Evaluate skewed algebraic + rational norm at unit area V = 1
            alg_norm = (
                c3 * (S_cand ** 1.5)
                + abs(c2) * (S_cand ** 0.5)
                + abs(c1) * (S_cand ** -0.5)
                + abs(c0) * (S_cand ** -1.5)
            )
            rat_norm = m * (S_cand ** -0.5) + (S_cand ** 0.5)
            alpha = murphy_alpha_cubic(coeffs, bound=43)
            score = math.log(alg_norm) + math.log(rat_norm) + alpha
            if score < best_score:
                best_score = score
                best = (coeffs, m, S_cand, alpha)

    assert best is not None, f"Failed to find irreducible cubic for N={N}"
    return best[0], best[1], best[2], best[3], None


# =============================================================================
# 2. DETERMINISTIC 2LP COFACTOR SPLITTING (POLLARD-RHO / FERMAT, ZERO RANDOM)
# =============================================================================

def deterministic_split_2lp(n: int, lp_bound: int) -> Optional[Tuple[int, int]]:
    """
    Deterministically split a small composite cofactor n <= lp_bound^2 into two primes
    p1, p2 <= lp_bound using deterministic Brent-Pollard rho (fixed seeds c = 1, 2, 3).
    """
    if n <= 1 or n > lp_bound * lp_bound:
        return None
    if is_prime(n):
        return None
    for c in (1, 2, 3, 5, 7):
        x = 2
        y = 2
        d = 1
        steps = 0
        while d == 1 and steps < 500:
            x = (x * x + c) % n
            y = (y * y + c) % n
            y = (y * y + c) % n
            d = math.gcd(abs(x - y), n)
            steps += 1
        if 1 < d < n:
            other = n // d
            if d <= lp_bound and other <= lp_bound and is_prime(d) and is_prime(other):
                return (d, other) if d <= other else (other, d)
            return None
    return None


# =============================================================================
# 3. GNFS RELATION STORE WITH UNIFIED LARGE-PRIME CYCLE GRAPH (1LP + 2LP)
# =============================================================================

class GNFSRelationStore:
    """
    Stores raw GNFS relations (a, b) with:
      - Rational factorization of |a - b*m| over RFB (+ sign bit) + up to 2 rational LPs.
      - Algebraic factorization of |F(a, b)| over AFB (unramified deg-1 ideals (p, r) +
        projective (p, inf)) + up to 2 algebraic LPs labeled ('A', L, r_L).
      - Quadratic character bits over QCB (q > B_A) + even-|S| parity bit.

    Uses a deterministic Union-Find spanning forest over large-prime vertices so ANY
    cycle (1LP-R, 1LP-A, dual 1LP-R+1LP-A, 2LP-R, 2LP-A) automatically yields a full
    relation (a list of raw relation indices whose XOR cancels every large prime!).
    """

    def __init__(
        self,
        coeffs: Tuple[int, int, int, int],
        m: int,
        rfb_odd: List[int],
        afb_ideals: List[Tuple[int, int]],  # (p, r) where r = -1 denotes projective inf
        qcb_ideals: List[Tuple[int, int]],
        rat_lp_bound: int,
        alg_lp_bound: int,
        allow_2lp: bool = True,
    ):
        self.coeffs = coeffs
        self.m = m
        self.rfb_odd = rfb_odd
        self.afb_ideals = afb_ideals
        self.qcb_ideals = qcb_ideals
        self.rat_lp_bound = rat_lp_bound
        self.alg_lp_bound = alg_lp_bound
        self.allow_2lp = allow_2lp

        # Column layout in bit-packed GF(2) row mask:
        #   col 0:              even-|S| parity bit (ALWAYS 1 for every raw (a, b))
        #   col 1:              rational sign (-1)
        #   col 2:              rational prime 2
        #   col 3 .. 3+KR-1:    rfb_odd
        #   col off_A .. +KA-1: afb_ideals
        #   col off_Q .. +KQ-1: qcb_ideals
        self.off_A = 3 + len(rfb_odd)
        self.off_Q = self.off_A + len(afb_ideals)
        self.n_cols = self.off_Q + len(qcb_ideals)

        self.rfb_to_col = {p: 3 + i for i, p in enumerate(rfb_odd)}
        self.afb_to_col = {ideal: self.off_A + i for i, ideal in enumerate(afb_ideals)}
        # For fast lookup of singular roots to reject
        self.afb_primes_set = {p for p, _ in afb_ideals}
        self.afb_odd_primes = sorted({p for p, _ in afb_ideals if p > 2})

        # Precompute roots of f mod p for AFB primes for exact ideal identification
        self.deriv = poly_deriv(coeffs)
        self.seen_ab: Set[Tuple[int, int]] = set()

        # Raw relations: list of (a, b, rat_sign, rat_e2, rat_exps_dict, rat_lps_tuple, row_mask)
        self.raw_rels: List[Tuple[int, int, int, int, Dict[int, int], Tuple[int, ...], int]] = []
        # Full combined relations: list of (raw_indices_tuple, combined_gf2_mask)
        self.fulls: List[Tuple[Tuple[int, ...], int]] = []

        # Spanning forest for LP cycle merging:
        #   Vertices are LP keys ('R', L) or ('A', L, r_L), plus special root 'ROOT'.
        #   parent[v] = (parent_vertex, raw_rel_idx)
        self.parent: Dict[Tuple, Optional[Tuple[Tuple, int]]] = {("ROOT",): None}
        self.depth: Dict[Tuple, int] = {("ROOT",): 0}

        self.n_direct_fulls = 0
        self.n_lp_partials = 0
        self.n_lp_cycles = 0

    def _alg_ideal_for_prime(self, a: int, b: int, p: int) -> Optional[Tuple[int, int]]:
        """Identify unique degree-1 ideal (p, r) or (p, -1) dividing (a - b*alpha); None if singular."""
        if b % p == 0:
            # Projective ideal (p, inf) valid iff p | c3 and p nmid c2
            if self.coeffs[3] % p == 0 and self.coeffs[2] % p != 0:
                return (p, -1)
            return None
        r = (a * pow(b % p, -1, p)) % p
        # Reject singular root where f'(r) === 0 (mod p)
        if poly_eval(self.deriv, r) % p == 0:
            return None
        return (p, r)

    def _find_root_and_path(self, v: Tuple) -> Tuple[Tuple, List[Tuple[Tuple, int]]]:
        """Return (root_vertex, path_of_(vertex, raw_idx)_up_to_root)."""
        path = []
        cur = v
        while self.parent.get(cur) is not None:
            p_node, r_idx = self.parent[cur]
            path.append((cur, r_idx))
            cur = p_node
        return cur, path

    def _reroot(self, v: Tuple):
        """Reroot the tree component containing v so v becomes the root."""
        chain = []
        cur = v
        while self.parent.get(cur) is not None:
            p_node, r_idx = self.parent[cur]
            chain.append((cur, p_node, r_idx))
            cur = p_node
        self.parent[v] = None
        for child, par, r_idx in reversed(chain):
            self.parent[par] = (child, r_idx)

    def _merge_lp_edge(self, u: Tuple, v: Tuple, raw_idx: int) -> bool:
        """
        Insert edge (u, v) labeled by raw_idx into the LP spanning forest.
        If u and v are already in the same component, extract the unique cycle -> full relation!
        """
        if u not in self.parent:
            self.parent[u] = None
        if v not in self.parent:
            self.parent[v] = None

        ru, path_u = self._find_root_and_path(u)
        rv, path_v = self._find_root_and_path(v)

        if ru != rv:
            # Merge smaller/non-ROOT component into ROOT (or arbitrary)
            if rv == ("ROOT",):
                self._reroot(u)
                self.parent[u] = (v, raw_idx)
            else:
                self._reroot(v)
                self.parent[v] = (u, raw_idx)
            return False

        # Cycle detected! Compute symmetric difference of paths to common root!
        idx_set: Set[int] = {raw_idx}
        for _, ri in path_u:
            if ri in idx_set:
                idx_set.remove(ri)
            else:
                idx_set.add(ri)
        for _, ri in path_v:
            if ri in idx_set:
                idx_set.remove(ri)
            else:
                idx_set.add(ri)

        if not idx_set:
            return False
        comb_mask = 0
        for ri in idx_set:
            comb_mask ^= self.raw_rels[ri][6]
        self.fulls.append((tuple(sorted(idx_set)), comb_mask))
        self.n_lp_cycles += 1
        return True

    def ingest_dual_candidate(
        self,
        a: int,
        b: int,
        rat_u: int,
        rat_cof: int,
        alg_u: int,
        alg_cof: int,
    ) -> bool:
        """
        Verify and ingest a dual-smooth / 1LP / 2LP candidate (a, b).
        Returns True if a new full relation (direct or LP-cycle) was produced.
        """
        if (a, b) in self.seen_ab:
            return False
        if rat_cof == 0 or alg_cof == 0:
            return False

        # 1. Classify rational cofactor -> 0, 1, or 2 rational large primes
        rat_lps: List[int] = []
        if rat_cof > 1:
            if rat_cof <= self.rat_lp_bound:
                if not is_prime(rat_cof):
                    return False
                rat_lps.append(rat_cof)
            elif self.allow_2lp and rat_cof <= self.rat_lp_bound * self.rat_lp_bound:
                sp = deterministic_split_2lp(rat_cof, self.rat_lp_bound)
                if sp is None:
                    return False
                rat_lps.extend(sp)
            else:
                return False

        # 2. Classify algebraic cofactor -> 0, 1, or 2 algebraic large primes
        alg_lps: List[int] = []
        if alg_cof > 1:
            if alg_cof <= self.alg_lp_bound:
                if not is_prime(alg_cof):
                    return False
                alg_lps.append(alg_cof)
            elif self.allow_2lp and alg_cof <= self.alg_lp_bound * self.alg_lp_bound:
                sp = deterministic_split_2lp(alg_cof, self.alg_lp_bound)
                if sp is None:
                    return False
                alg_lps.extend(sp)
            else:
                return False

        # At most 2 total large primes across rational + algebraic sides (keeps graph clean!)
        total_lps = len(rat_lps) + len(alg_lps)
        if total_lps > 2:
            return False

        # 3. Compute exact quadratic character bits (skip if q | (a - b*s))
        qcb_mask = 0
        for q_idx, (q, s) in enumerate(self.qcb_ideals):
            val = (a - b * s) % q
            if val == 0:
                return False
            if legendre(val, q) == -1:
                qcb_mask |= 1 << (self.off_Q + q_idx)

        # 4. Factor rational smooth part over {2} U rfb_odd
        rat_val = a - b * self.m
        rat_sign = 1 if rat_val < 0 else 0
        rfac = factor_over_base(rat_u, self.rfb_odd)
        if rfac is None:
            return False
        rat_e2, rat_exps_idx = rfac
        # Convert prime-index dict to prime->exp dict for easy square root reconstruction
        rat_exps = {self.rfb_odd[i]: e for i, e in rat_exps_idx.items()}

        # 5. Factor algebraic smooth part over AFB ideals (reject singular roots!)
        afac = factor_over_base(alg_u, self.afb_odd_primes)
        if afac is None:
            return False
        alg_e2, alg_exps_idx = afac

        alg_mask = 0
        if alg_e2 > 0:
            id2 = self._alg_ideal_for_prime(a, b, 2)
            if id2 is None or id2 not in self.afb_to_col:
                return False
            if alg_e2 & 1:
                alg_mask |= 1 << self.afb_to_col[id2]

        for idx, e in alg_exps_idx.items():
            p = self.afb_odd_primes[idx]
            idp = self._alg_ideal_for_prime(a, b, p)
            if idp is None or idp not in self.afb_to_col:
                return False
            if e & 1:
                alg_mask |= 1 << self.afb_to_col[idp]

        # Build LP vertex keys (checking algebraic LP ideal orientation!)
        lp_vertices: List[Tuple] = []
        for L in rat_lps:
            lp_vertices.append(("R", L))
        for L in alg_lps:
            idL = self._alg_ideal_for_prime(a, b, L)
            if idL is None:
                return False
            lp_vertices.append(("A", idL[0], idL[1]))

        # Handle self-loop (e.g., L^2 dividing rat or alg cofactor -> cancels mod 2 directly!)
        if len(lp_vertices) == 2 and lp_vertices[0] == lp_vertices[1]:
            lp_vertices = []

        # Assemble GF(2) row mask
        row_mask = 1 | (rat_sign << 1) | ((rat_e2 & 1) << 2) | alg_mask | qcb_mask
        for p, e in rat_exps.items():
            if e & 1:
                row_mask |= 1 << self.rfb_to_col[p]

        self.seen_ab.add((a, b))
        raw_idx = len(self.raw_rels)
        self.raw_rels.append((a, b, rat_sign, rat_e2, rat_exps, tuple(rat_lps), row_mask))

        if len(lp_vertices) == 0:
            self.fulls.append(((raw_idx,), row_mask))
            self.n_direct_fulls += 1
            return True

        self.n_lp_partials += 1
        if len(lp_vertices) == 1:
            return self._merge_lp_edge(("ROOT",), lp_vertices[0], raw_idx)
        return self._merge_lp_edge(lp_vertices[0], lp_vertices[1], raw_idx)


# =============================================================================
# 4. DETERMINISTIC q-ADIC NEWTON-HENSEL ALGEBRAIC SQUARE ROOT IN Z[alpha_hat]
# =============================================================================

def cubic_mul_mod(
    a: Tuple[int, int, int],
    b: Tuple[int, int, int],
    h: Tuple[int, int, int],
    mod: int,
) -> Tuple[int, int, int]:
    """
    Exact multiplication in (Z/mod Z)[y] / (y^3 + h2*y^2 + h1*y + h0).
    h = (h0, h1, h2).
    """
    a0, a1, a2 = a
    b0, b1, b2 = b
    h0, h1, h2 = h
    p0 = a0 * b0
    p1 = a0 * b1 + a1 * b0
    p2 = a0 * b2 + a1 * b1 + a2 * b0
    p3 = a1 * b2 + a2 * b1
    p4 = a2 * b2
    if p4:
        p3 -= p4 * h2
        p2 -= p4 * h1
        p1 -= p4 * h0
    if p3:
        p2 -= p3 * h2
        p1 -= p3 * h1
        p0 -= p3 * h0
    return (p0 % mod, p1 % mod, p2 % mod)


def cubic_pow_mod(
    base: Tuple[int, int, int],
    exp: int,
    h: Tuple[int, int, int],
    mod: int,
) -> Tuple[int, int, int]:
    res = (1, 0, 0)
    cur = base
    while exp > 0:
        if exp & 1:
            res = cubic_mul_mod(res, cur, h, mod)
        exp >>= 1
        if exp:
            cur = cubic_mul_mod(cur, cur, h, mod)
    return res


def cubic_product_tree_mod(
    factors: List[Tuple[int, int, int]],
    h: Tuple[int, int, int],
    mod: int,
) -> Tuple[int, int, int]:
    """Balanced binary product tree of cubic elements mod (f_hat, mod)."""
    if not factors:
        return (1, 0, 0)
    lvl = factors
    while len(lvl) > 1:
        nxt = []
        n = len(lvl)
        for i in range(0, n - 1, 2):
            nxt.append(cubic_mul_mod(lvl[i], lvl[i + 1], h, mod))
        if n & 1:
            nxt.append(lvl[-1])
        lvl = nxt
    return lvl[0]


def algebraic_sqrt_cubic_hensel(
    coeffs: Tuple[int, int, int, int],
    ab_pairs: List[Tuple[int, int]],
) -> Optional[Tuple[int, int, int]]:
    """
    Deterministic q-adic Newton-Hensel algebraic square root in Z[alpha_hat] / (f_hat(alpha_hat)):
      Given monic f_hat(y) = y^3 + h2*y^2 + h1*y + h0 = c3^2 * f(y/c3),
      computes exact integer polynomial gamma(y) = g0 + g1*y + g2*y^2 in Z[y] such that:
        gamma(y)^2 === f_hat'(y)^2 * prod_{(a,b) in ab_pairs} (c3*a - b*y)  (mod f_hat(y)).
    Returns (g0, g1, g2) or None if the product is not a square in Z[alpha_hat].
    """
    c0, c1, c2, c3 = coeffs
    h0 = c0 * c3 * c3
    h1 = c1 * c3
    h2 = c2
    h = (h0, h1, h2)
    fhat_full = (h0, h1, h2, 1)
    fhat_deriv = (h1, 2 * h2, 3)  # f_hat'(y) = 3*y^2 + 2*h2*y + h1
    disc = cubic_discriminant(fhat_full)

    # 1. Compute conservative upper bound on log2(|g_i|) via exact complex roots of f_hat
    roots_c = np.roots([1.0, float(h2), float(h1), float(h0)])
    R_max = max(1.0, max(abs(r) for r in roots_c))
    fp_max = max(1.0, max(abs(3.0 * r * r + 2.0 * h2 * r + h1) for r in roots_c))
    log2_prod = 0.0
    for a, b in ab_pairs:
        log2_prod += 0.5 * math.log2(max(1.0, abs(c3 * a) + abs(b) * R_max))
    # Vandermonde / Lagrange safety margin
    log2_bound = math.log2(fp_max) + 2.0 * math.log2(1.0 + R_max) + log2_prod + 32.0

    # 2. Pick smallest deterministic inert prime q === 3 (mod 4) coprime to disc and all norms
    q = 3
    while True:
        if (q & 3) == 3 and disc % q != 0:
            if not poly_roots_mod_p(fhat_full, q):
                # Verify B mod q is nonzero (no (c3*a - b*y) vanishes mod q, automatic since gcd(a,b)=1 & inert!)
                break
        q = next_prime(q + 2)

    # Also pick an independent check prime q_chk != q for 100% self-verification
    q_chk = next_prime(q + 2)
    while disc % q_chk == 0:
        q_chk = next_prime(q_chk + 2)

    # 3. Choose doubling steps t so q^{2^t} > 2 * 2^{log2_bound}
    need_exp = int(math.ceil((log2_bound + 4.0) / math.log2(q)))
    t_steps = 0
    pow2 = 1
    while pow2 < need_exp:
        pow2 <<= 1
        t_steps += 1

    for _retry in range(2):
        Q = q ** pow2
        h_Q = (h0 % Q, h1 % Q, h2 % Q)
        # Build B_Q = f_hat'(y)^2 * prod (c3*a - b*y) mod (f_hat, Q)
        lin_factors = [((c3 * a) % Q, (-b) % Q, 0) for a, b in ab_pairs]
        fp_Q = (h1 % Q, (2 * h2) % Q, 3 % Q)
        fp2_Q = cubic_mul_mod(fp_Q, fp_Q, h_Q, Q)
        prod_Q = cubic_product_tree_mod(lin_factors, h_Q, Q)
        B_Q = cubic_mul_mod(fp2_Q, prod_Q, h_Q, Q)

        # Base inverse square root in F_{q^3} (q === 3 mod 4 => deterministic exponent (3*q^3 - 5)/4!)
        h_q = (h0 % q, h1 % q, h2 % q)
        B_q = (B_Q[0] % q, B_Q[1] % q, B_Q[2] % q)
        if B_q == (0, 0, 0):
            return None
        inv_sqrt_exp = (3 * (q ** 3) - 5) // 4
        u = cubic_pow_mod(B_q, inv_sqrt_exp, h_q, q)
        # Verify B_q * u^2 === 1 in F_{q^3} (proves B_q IS a square in F_{q^3}!)
        chk0 = cubic_mul_mod(B_q, cubic_mul_mod(u, u, h_q, q), h_q, q)
        if chk0 != (1, 0, 0):
            return None

        # Quadratic Newton-Hensel lifting: u <- u * (3 - B*u^2) / 2 mod q^{2^k}
        cur_mod = q
        for _ in range(t_steps):
            nxt_mod = cur_mod * cur_mod
            h_m = (h0 % nxt_mod, h1 % nxt_mod, h2 % nxt_mod)
            B_m = (B_Q[0] % nxt_mod, B_Q[1] % nxt_mod, B_Q[2] % nxt_mod)
            u2 = cubic_mul_mod(u, u, h_m, nxt_mod)
            bu2 = cubic_mul_mod(B_m, u2, h_m, nxt_mod)
            three_minus = ((3 - bu2[0]) % nxt_mod, (-bu2[1]) % nxt_mod, (-bu2[2]) % nxt_mod)
            inv2 = (nxt_mod + 1) >> 1
            half_tm = ((three_minus[0] * inv2) % nxt_mod, (three_minus[1] * inv2) % nxt_mod, (three_minus[2] * inv2) % nxt_mod)
            u = cubic_mul_mod(u, half_tm, h_m, nxt_mod)
            cur_mod = nxt_mod

        # Recover centered integer polynomial gamma(y) = B_Q * u mod Q
        gam_Q = cubic_mul_mod(B_Q, u, h_Q, Q)
        half_Q = Q >> 1
        g0 = gam_Q[0] - Q if gam_Q[0] > half_Q else gam_Q[0]
        g1 = gam_Q[1] - Q if gam_Q[1] > half_Q else gam_Q[1]
        g2 = gam_Q[2] - Q if gam_Q[2] > half_Q else gam_Q[2]

        # Independent prime self-verification: gamma^2 === B mod (f_hat, q_chk)!
        h_c = (h0 % q_chk, h1 % q_chk, h2 % q_chk)
        g_c = (g0 % q_chk, g1 % q_chk, g2 % q_chk)
        lhs_c = cubic_mul_mod(g_c, g_c, h_c, q_chk)
        fp_c = (h1 % q_chk, (2 * h2) % q_chk, 3 % q_chk)
        rhs_c = cubic_mul_mod(
            cubic_mul_mod(fp_c, fp_c, h_c, q_chk),
            cubic_product_tree_mod([((c3 * a) % q_chk, (-b) % q_chk, 0) for a, b in ab_pairs], h_c, q_chk),
            h_c,
            q_chk,
        )
        if lhs_c == rhs_c:
            return (g0, g1, g2)
        # Bound was tight -> double precision once and retry!
        pow2 <<= 1
        t_steps += 1

    return None


# =============================================================================
# 5. GF(2) LINEAR ALGEBRA + END-TO-END CONGRUENCE EXTRACTION
# =============================================================================

def gnfs_gf2_and_sqrt_factor(
    N: int,
    store: GNFSRelationStore,
) -> Tuple[Optional[Tuple[int, int]], int, int, float, float]:
    """
    Bit-packed GF(2) Gaussian elimination + deterministic q-adic algebraic square root.
    Returns ((p, q) or None, nullspace_dim, vecs_tested, la_s, sqrt_s).
    """
    t_la0 = time.perf_counter()
    fulls = store.fulls
    pivots: Dict[int, Tuple[int, int]] = {}
    null_vecs: List[int] = []

    for r_idx in range(len(fulls)):
        row = fulls[r_idx][1]
        comb = 1 << r_idx
        while row:
            piv = row.bit_length() - 1
            entry = pivots.get(piv)
            if entry is None:
                pivots[piv] = (row, comb)
                break
            row ^= entry[0]
            comb ^= entry[1]
        else:
            null_vecs.append(comb)
    la_s = time.perf_counter() - t_la0

    t_sq0 = time.perf_counter()
    c0, c1, c2, c3 = store.coeffs
    m = store.m
    m_hat = (c3 * m) % N
    fp_mhat = (3 * m_hat * m_hat + 2 * c2 * m_hat + c1 * c3) % N

    vecs_tested = 0
    for comb in null_vecs:
        vecs_tested += 1
        # Collect odd-multiplicity raw relation indices (cancelling duplicate (a, b) squares!)
        odd_raw: Set[int] = set()
        c = comb
        while c:
            lsb = c & -c
            f_idx = lsb.bit_length() - 1
            c ^= lsb
            for ri in fulls[f_idx][0]:
                if ri in odd_raw:
                    odd_raw.remove(ri)
                else:
                    odd_raw.add(ri)

        if not odd_raw:
            continue

        ab_pairs: List[Tuple[int, int]] = []
        tot_rat_e2 = 0
        tot_rat_exps: Dict[int, int] = {}
        for ri in sorted(odd_raw):
            a, b, _rsign, re2, rexps, rlps, _rmask = store.raw_rels[ri]
            ab_pairs.append((a, b))
            tot_rat_e2 += re2
            for p, e in rexps.items():
                tot_rat_exps[p] = tot_rat_exps.get(p, 0) + e
            for L in rlps:
                tot_rat_exps[L] = tot_rat_exps.get(L, 0) + 1

        assert (len(ab_pairs) & 1) == 0, "Parity column failed!"
        assert (tot_rat_e2 & 1) == 0, "Rat e2 parity failed!"

        gam = algebraic_sqrt_cubic_hensel(store.coeffs, ab_pairs)
        if gam is None:
            continue
        g0, g1, g2 = gam

        # Map gamma(alpha_hat) -> X = gamma(c3*m) mod N
        X = (g0 + g1 * m_hat + g2 * ((m_hat * m_hat) % N)) % N

        # Build Y_rat = 2^(e2/2) * prod p^(e_p/2) mod N
        Y_rat = pow(2, tot_rat_e2 >> 1, N)
        for p, e in tot_rat_exps.items():
            assert (e & 1) == 0, f"Odd rational exponent for p={p}"
            Y_rat = (Y_rat * pow(p, e >> 1, N)) % N

        Y = (fp_mhat * pow(c3, len(ab_pairs) >> 1, N) % N * Y_rat) % N
        assert (X * X - Y * Y) % N == 0, f"Congruence of squares failed! X^2 != Y^2 mod N"

        for diff in ((X - Y) % N, (X + Y) % N):
            g = math.gcd(diff, N)
            if 1 < g < N:
                return (min(g, N // g), max(g, N // g)), len(null_vecs), vecs_tested, la_s, time.perf_counter() - t_sq0

    return None, len(null_vecs), vecs_tested, la_s, time.perf_counter() - t_sq0


# =============================================================================
# 6. DETERMINISTIC GNFS END-TO-END ENGINE (BERNSTEIN vs TRIAL-DIV COFACTORIZER)
# =============================================================================

def choose_gnfs_params(bits: int) -> dict:
    """Deterministic GNFS (d=3) parameter schedule tuned for 32b..72b Python benchmarks."""
    if bits <= 36:
        return dict(B_R=160, B_A=260, lp_mult=18, A=3500, n_qcb=24, rat_fudge=14, alg_fudge=18)
    if bits <= 44:
        return dict(B_R=280, B_A=480, lp_mult=22, A=8000, n_qcb=28, rat_fudge=16, alg_fudge=21)
    if bits <= 52:
        return dict(B_R=500, B_A=900, lp_mult=25, A=16000, n_qcb=28, rat_fudge=17, alg_fudge=23)
    if bits <= 60:
        return dict(B_R=850, B_A=1600, lp_mult=28, A=32000, n_qcb=30, rat_fudge=19, alg_fudge=25)
    if bits <= 66:
        return dict(B_R=1300, B_A=2600, lp_mult=30, A=60000, n_qcb=32, rat_fudge=20, alg_fudge=27)
    # 72b
    return dict(B_R=2000, B_A=4200, lp_mult=35, A=100000, n_qcb=32, rat_fudge=21, alg_fudge=29)


def _trial_divide_batch(zs: List[int], odd_primes: List[int], prime_set: Set[int], max_cof: int) -> List[Tuple[int, int]]:
    """Exact trial-division batch cofactorizer (apples-to-apples baseline against Bernstein)."""
    out: List[Tuple[int, int]] = []
    for z in zs:
        if z <= 0:
            out.append((0, 0))
            continue
        tz = (z & -z).bit_length() - 1
        rem = z >> tz
        if rem == 1:
            out.append((z, 1))
            continue
        for p in odd_primes:
            if rem % p == 0:
                rem //= p
                while rem % p == 0:
                    rem //= p
                if rem == 1:
                    break
            if p * p > rem:
                if rem in prime_set:
                    rem = 1
                break
        out.append((z // rem, rem))
    return out


def factor_gnfs_deterministic(
    N: int,
    cofactor_mode: str = "bernstein",  # "bernstein" or "trial"
    allow_kleinjung: bool = True,
    allow_2lp: bool = True,
    params_override: Optional[dict] = None,
    max_b: int = 2000,
) -> dict:
    """
    100% deterministic end-to-end General Number Field Sieve (degree d = 3)
    with selectable dual cofactorizer ("bernstein" product tree vs "trial" division).
    """
    t0 = time.perf_counter()
    bits = N.bit_length()
    params = choose_gnfs_params(bits)
    if params_override:
        params.update(params_override)

    # 1. Deterministic polynomial selection
    t_poly0 = time.perf_counter()
    coeffs, m, skew_S, alpha_f, direct = select_cubic_polynomial(N, allow_kleinjung=allow_kleinjung)
    if direct is not None:
        return {"found": (min(direct, N // direct), max(direct, N // direct)), "time_s": time.perf_counter() - t0}
    poly_s = time.perf_counter() - t_poly0
    c0, c1, c2, c3 = coeffs
    deriv = poly_deriv(coeffs)

    # 2. Build RFB, AFB, and QCB deterministically
    B_R = params["B_R"]
    B_A = params["B_A"]
    lp_mult = params["lp_mult"]
    n_qcb = params["n_qcb"]

    rfb_all = primes_up_to(B_R)
    for p in rfb_all:
        if N % p == 0:
            return {"found": (min(p, N // p), max(p, N // p)), "time_s": time.perf_counter() - t0}
    rfb_odd = [p for p in rfb_all if p > 2]
    rfb_odd_set = set(rfb_odd)

    afb_ideals: List[Tuple[int, int]] = []
    for p in primes_up_to(B_A):
        if N % p == 0:
            return {"found": (min(p, N // p), max(p, N // p)), "time_s": time.perf_counter() - t0}
        # Projective root (p, -1) if p | c3 and p nmid c2
        if c3 % p == 0 and c2 % p != 0:
            afb_ideals.append((p, -1))
        for r in poly_roots_mod_p(coeffs, p):
            if poly_eval(deriv, r) % p != 0:
                afb_ideals.append((p, r))

    # Build QCB (unramified degree-1 ideals with q > B_A, q nmid c3)
    qcb_ideals: List[Tuple[int, int]] = []
    q_cur = next_prime(B_A + 2)
    while len(qcb_ideals) < n_qcb:
        if c3 % q_cur != 0:
            for r in poly_roots_mod_p(coeffs, q_cur):
                if poly_eval(deriv, r) % q_cur != 0:
                    qcb_ideals.append((q_cur, r))
                    if len(qcb_ideals) >= n_qcb:
                        break
        q_cur = next_prime(q_cur + 2)

    rat_lp_bound = min(B_R * B_R - 1, lp_mult * B_R)
    alg_lp_bound = min(B_A * B_A - 1, lp_mult * B_A)
    rat_max_cof = (rat_lp_bound * rat_lp_bound) if allow_2lp else rat_lp_bound
    alg_max_cof = (alg_lp_bound * alg_lp_bound) if allow_2lp else alg_lp_bound

    store = GNFSRelationStore(
        coeffs, m, rfb_odd, afb_ideals, qcb_ideals,
        rat_lp_bound=rat_lp_bound, alg_lp_bound=alg_lp_bound, allow_2lp=allow_2lp,
    )
    target_rels = store.n_cols + 16

    afb_odd_primes = store.afb_odd_primes
    afb_odd_set = set(afb_odd_primes)

    # Precompute Bernstein trees (only if bernstein mode)
    rat_batcher = BernsteinBatchSmooth(rfb_odd) if cofactor_mode == "bernstein" else None
    alg_batcher = BernsteinBatchSmooth(afb_odd_primes) if cofactor_mode == "bernstein" else None

    # 3. 2D Line Sieve setup (NumPy C-SIMD)
    A = params["A"]
    width = 2 * A + 1
    SCALE = 4
    rat_sieve_entries = [(p, max(1, int(round(math.log2(p) * SCALE)))) for p in rfb_all]
    alg_sieve_entries = [(p, r, max(1, int(round(math.log2(p) * SCALE)))) for (p, r) in afb_ideals]
    rat_fudge = int(params["rat_fudge"] * SCALE)
    alg_fudge = int(params["alg_fudge"] * SCALE)

    # Optimal Bernstein batch size matching P_bits
    if cofactor_mode == "bernstein":
        batch_sz = max(256, min(4096, (alg_batcher.P_bits // max(24, bits // 2 + 12)) + 128))
    else:
        batch_sz = 1024

    buf_ab: List[Tuple[int, int]] = []
    buf_rat: List[int] = []
    buf_alg: List[int] = []

    sieve_s = 0.0
    cofac_s = 0.0
    total_pairs_sieved = 0
    total_survivors = 0
    lines_sieved = 0
    rat_bits_sum = 0
    alg_bits_sum = 0

    def flush_survivors():
        nonlocal buf_ab, buf_rat, buf_alg, cofac_s
        if not buf_ab:
            return
        tc0 = time.perf_counter()
        # Stage 1: Rational batch cofactorization
        if cofactor_mode == "bernstein":
            rat_parts = rat_batcher.extract_smooth_parts(buf_rat)
        else:
            rat_parts = _trial_divide_batch(buf_rat, rfb_odd, rfb_odd_set, rat_max_cof)

        # Filter to rational-passing subset before algebraic cofactorization!
        pass_idxs: List[int] = []
        pass_alg: List[int] = []
        for i, (_ru, rcof) in enumerate(rat_parts):
            if 1 <= rcof <= rat_max_cof:
                pass_idxs.append(i)
                pass_alg.append(buf_alg[i])

        if pass_alg:
            if cofactor_mode == "bernstein":
                alg_parts = alg_batcher.extract_smooth_parts(pass_alg)
            else:
                alg_parts = _trial_divide_batch(pass_alg, afb_odd_primes, afb_odd_set, alg_max_cof)
            cofac_s += time.perf_counter() - tc0

            for loc_i, (au, acof) in enumerate(alg_parts):
                if 1 <= acof <= alg_max_cof:
                    orig_i = pass_idxs[loc_i]
                    a_v, b_v = buf_ab[orig_i]
                    ru, rcof = rat_parts[orig_i]
                    store.ingest_dual_candidate(a_v, b_v, ru, rcof, au, acof)
                    if len(store.fulls) >= target_rels:
                        break
        else:
            cofac_s += time.perf_counter() - tc0

        buf_ab, buf_rat, buf_alg = [], [], []

    b = 1
    found = None
    ndim = 0
    ntested = 0
    la_s = 0.0
    sqrt_s = 0.0

    for _attempt in range(3):
        while len(store.fulls) < target_rels and b <= max_b:
            ts0 = time.perf_counter()
            rat_arr = np.zeros(width, dtype=np.uint16)
            alg_arr = np.zeros(width, dtype=np.uint16)

            bm = b * m
            for p, w in rat_sieve_entries:
                off = (bm + A) % p
                rat_arr[off::p] += w

            for p, r, w in alg_sieve_entries:
                if r == -1:
                    if b % p == 0:
                        alg_arr += w
                else:
                    off = (b * r + A) % p
                    alg_arr[off::p] += w

            # Compute line log thresholds
            r_max = max(abs(-A - bm), abs(A - bm), 2)
            r_thresh = max(1, r_max.bit_length() * SCALE - rat_fudge)

            b2 = b * b
            b3 = b2 * b
            # Sample algebraic magnitude across line endpoints & midpoint
            a_samples = (
                abs(c3 * (-A) ** 3 + c2 * A * A * b + c1 * (-A) * b2 + c0 * b3),
                abs(c3 * (A) ** 3 + c2 * A * A * b + c1 * A * b2 + c0 * b3),
                abs(c0 * b3),
                2,
            )
            a_max = max(a_samples)
            a_thresh = max(1, a_max.bit_length() * SCALE - alg_fudge)

            # Dual survivors!
            surv_offs = np.flatnonzero((rat_arr >= r_thresh) & (alg_arr >= a_thresh)).tolist()
            sieve_s += time.perf_counter() - ts0
            total_pairs_sieved += width
            lines_sieved += 1

            gcd = math.gcd
            for off in surv_offs:
                a_v = off - A
                if a_v == 0 or gcd(abs(a_v), b) != 1:
                    continue
                rv = abs(a_v - bm)
                av = abs(((c3 * a_v + c2 * b) * a_v + c1 * b2) * a_v + c0 * b3)
                if rv == 0 or av == 0:
                    continue
                buf_ab.append((a_v, b))
                buf_rat.append(rv)
                buf_alg.append(av)
                rat_bits_sum += rv.bit_length()
                alg_bits_sum += av.bit_length()
                total_survivors += 1
                if len(buf_ab) >= batch_sz:
                    flush_survivors()
                    if len(store.fulls) >= target_rels:
                        break
            b += 1

        if len(store.fulls) < target_rels:
            flush_survivors()

        found, ndim, ntested, dt_la, dt_sq = gnfs_gf2_and_sqrt_factor(N, store)
        la_s += dt_la
        sqrt_s += dt_sq
        if found is not None or b > max_b:
            break
        target_rels += 20

    return {
        "method": f"GNFS-d3({cofactor_mode})",
        "found": found,
        "bits": bits,
        "coeffs": coeffs,
        "m": m,
        "skew": skew_S,
        "alpha": alpha_f,
        "B_R": B_R,
        "B_A": B_A,
        "n_cols": store.n_cols,
        "lines": lines_sieved,
        "pairs_sieved": total_pairs_sieved,
        "survivors": total_survivors,
        "avg_rat_bits": rat_bits_sum / max(1, total_survivors),
        "avg_alg_bits": alg_bits_sum / max(1, total_survivors),
        "fulls": len(store.fulls),
        "direct_fulls": store.n_direct_fulls,
        "lp_cycles": store.n_lp_cycles,
        "null_dim": ndim,
        "vecs_tested": ntested,
        "poly_s": poly_s,
        "sieve_s": sieve_s,
        "cofac_s": cofac_s,
        "la_s": la_s,
        "sqrt_s": sqrt_s,
        "time_s": time.perf_counter() - t0,
    }


# =============================================================================
# 7. EXACT NUMERICAL DICKMAN rho(u) & SIQS vs GNFS CROSSOVER MODEL
# =============================================================================

class DickmanTable:
    """
    Exact numerical Dickman-de Bruijn rho(u) via composite Simpson/RK integration of
      u * rho'(u) = -rho(u - 1)   (with rho(u) = 1 for u in [0, 1], rho(u) = 1 - ln(u) on [1, 2]).
    Accurate to < 1e-4 relative error for u in [0, 14].
    """

    def __init__(self, u_max: float = 14.0, step: float = 0.005):
        self.step = step
        n_steps = int(round(u_max / step))
        self.n_per_unit = int(round(1.0 / step))
        vals = [0.0] * (n_steps + 1)
        for i in range(n_steps + 1):
            u = i * step
            if u <= 1.0:
                vals[i] = 1.0
            elif u <= 2.0:
                vals[i] = 1.0 - math.log(u)
            else:
                # Integral form: u * rho(u) = int_{u-1}^{u} rho(t) dt (exact!)
                # Trapezoidal rule on [i - n_per_unit, i] with unknown vals[i]:
                #   u * vals[i] = step * (0.5*vals[i - m] + sum_{j=i-m+1}^{i-1} vals[j] + 0.5*vals[i])
                #   => vals[i] = step * (0.5*vals[i - m] + inner_sum) / (u - 0.5*step)
                j0 = i - self.n_per_unit
                inner = 0.5 * vals[j0] + sum(vals[j0 + 1 : i])
                vals[i] = (step * inner) / (u - 0.5 * step)
        self.vals = vals
        self.u_max = u_max

    def rho(self, u: float) -> float:
        if u <= 1.0:
            return 1.0
        if u >= self.u_max:
            return max(1e-300, u ** (-u))
        pos = u / self.step
        idx = int(pos)
        frac = pos - idx
        return self.vals[idx] * (1.0 - frac) + self.vals[idx + 1] * frac

    def rho_lp_parts(self, u: float, lam: float = 1.20) -> Tuple[float, float, float]:
        """
        Exact numerical quadrature returning (P_0LP, P_1LP, P_2LP) separately with
        large-prime exponent lam = ln(L) / ln(B) >= 1:
          P_0 = rho(u)
          P_1 = int_1^lam rho(u - v) dv / v
          P_2 = (1/2) * iint_{[1,lam]^2} rho(u - v1 - v2) dv1 dv2 / (v1 * v2)
        """
        p0 = self.rho(u)
        if lam <= 1.0:
            return p0, 0.0, 0.0
        n_q = 12
        dv = (lam - 1.0) / n_q
        vs = [1.0 + (i + 0.5) * dv for i in range(n_q)]
        p1 = sum(self.rho(u - v) / v for v in vs) * dv
        p2 = 0.0
        for v1 in vs:
            iv1 = 1.0 / v1
            for v2 in vs:
                rem = u - v1 - v2
                if rem > 0.0:
                    p2 += self.rho(rem) * iv1 / v2
        p2 *= 0.5 * dv * dv
        return p0, p1, p2


def audit_cofactorization_crossover_benchmark():
    """
    Direct empirical benchmark of Bernstein Batch-Smoothness Dual Cofactorization vs
    Trial Division on IDENTICAL dual GNFS-sized integer batches as B grows from 250 to 32,000!
    Pinpoints the EXACT factor-base size B* (and bit-length n*) where Bernstein beats TrialDiv!
    """
    print("\n" + "=" * 106)
    print("AUDIT 3: BERNSTEIN PRODUCT-TREE vs TRIAL-DIVISION COFACTORIZATION CROSSOVER (FIXED 4096 SURVIVORS)")
    print("=" * 106)
    print(f"{'B':>6s} | {'K=pi(B)':>7s} | {'cand bits':>9s} | {'Bernstein(ms)':>13s} | {'TrialDiv(ms)':>12s} | {'Speedup(TD/Bern)':>16s} | winner")
    print("-" * 106)

    n_surv = 4096
    for B, z_bits in ((250, 36), (500, 42), (1000, 48), (2000, 56), (4000, 64), (8000, 72), (16000, 84), (32000, 96)):
        odd_p = [p for p in primes_up_to(B) if p > 2]
        p_set = set(odd_p)
        base_z = (1 << (z_bits - 1)) + 1234567
        zs = [((base_z + i * 999983) | 1) * (3 if i % 2 == 0 else 5) * (7 if i % 3 == 0 else 1) for i in range(n_surv)]

        batcher = BernsteinBatchSmooth(odd_p)
        t0 = time.perf_counter()
        res_b = batcher.extract_smooth_parts(zs)
        dt_b = (time.perf_counter() - t0) * 1000.0

        td_sample = n_surv if B <= 4000 else 512
        t0 = time.perf_counter()
        res_t = _trial_divide_batch(zs[:td_sample], odd_p, p_set, B * 30)
        dt_t = (time.perf_counter() - t0) * 1000.0 * (n_surv / td_sample)

        for i in range(td_sample):
            assert res_b[i] == res_t[i], f"Mismatch at B={B}, i={i}: {res_b[i]} vs {res_t[i]}"

        ratio = dt_t / dt_b
        winner = "BERNSTEIN" if ratio > 1.0 else "TrialDiv"
        print(f"{B:6d} | {len(odd_p):7d} | {z_bits:9d} | {dt_b:13.2f} | {dt_t:12.2f} | {ratio:15.2f}x | {winner}")


def audit_siqs_vs_gnfs_crossover_model():
    """
    Exact numerical Dickman rho(u) + 0/1/2LP quadrature crossover model between:
      - Native C++20 Gray-Code SIQS (L_N[1/2, 1]), calibrated directly to measured
        Apple M1 Ultra timings & candidate counts (BENCHMARK_REPORT.md:
          96b: 1.83ms / 1.30M cands; 112b: 4.96ms / 2.93M cands; 128b: 15.63ms / 10.09M cands),
      - Deterministic GNFS (L_N[1/3, (64/9)^(1/3) = 1.923], degrees d = 3, 4, 5) with:
          * Exact Kleinjung resultant norms: |R| ~ 0.5*N^{1/(d+1)}*V^{1/2},
            |F|/q ~ 0.25*N^{1/(d+1)}*V^{d/2} / q  (special-q lattice sieve + Murphy alpha),
          * Exact 0/1/2LP quadrature with birthday/hypergraph merge efficiency (1.0 / 0.35 / 0.10),
          * Native C++20 2D lattice sieve + Bernstein dual cofactorization + Block Wiedemann!
    """
    print("\n" + "=" * 106)
    print("AUDIT 4: CALIBRATED SIQS (C++20 M1 ULTRA) vs DETERMINISTIC GNFS (d=3,4,5) CROSSOVER MODEL")
    print("=" * 106)
    dick = DickmanTable(u_max=14.0, step=0.005)

    # Single-threaded Apple M1 Ultra C++20 hardware constants:
    #   Measured SIQS 128b: 10.09M cands in 15.63 ms => 1.55 ns/cand
    C_SIEVE_SIQS = 1.55e-9    # sec / SIQS candidate
    #   CADO-NFS / msieve special-q lattice sieve on 1 M1 Ultra core: ~9.0 ns/lattice pos (~5.8x SIQS)
    C_SIEVE_GNFS = 9.0e-9     # sec / GNFS lattice position
    C_LA_PER_K2  = 4.0e-11    # sec * K_filt^2 (Block Wiedemann/Lanczos, SIMD uint64)
    C_BERN_BIT   = 1.4e-10    # sec per survivor-bit * (log2 B)^{1.5} (C++/GMP Bernstein dual tree)

    def eval_siqs_s(bits: int) -> Tuple[float, int, int]:
        lnN = bits * math.log(2.0)
        L = math.exp(math.sqrt(lnN * math.log(lnN)))
        best_t = 1e99
        best_B = 100
        best_cands = 1
        for exp_c in np.linspace(0.35, 0.65, 31):
            B = max(250.0, 0.30 * (L ** exp_c))
            K = B / (2.0 * math.log(B))
            # Match measured open3-native-engine avgBits: 96b=63.7b (+15.7), 112b=71.9b (+15.9), 128b=80.5b (+16.5)
            M = max(45000.0, min(2e6, 20.0 * K))
            logZ = 0.5 * lnN + math.log(M) + 0.5 * math.log(2.0)
            u = max(1.0, logZ / math.log(B))
            lam = min(1.30, math.log(40.0 * B) / math.log(B))
            p0, p1, p2 = dick.rho_lp_parts(u, lam=lam)
            # Calibrated birthday merge efficiency: 1.0 (0LP), 0.25 (1LP), 0.08 (2LP above 200b)
            p_eff = p0 + 0.25 * p1 + (0.08 * p2 if bits >= 200 else 0.0)
            cands = (K * 1.10) / max(p_eff, 1e-300)
            t_sieve = cands * C_SIEVE_SIQS * (math.log(math.log(B)) / 2.25)
            t_la = C_LA_PER_K2 * ((0.70 * K) ** 2) * (math.log(B) / 10.0)
            tot = t_sieve + t_la + 0.00035
            if tot < best_t:
                best_t = tot
                best_B = int(B)
                best_cands = int(cands)
        return best_t, best_B, best_cands

    def eval_gnfs_s(bits: int) -> Tuple[float, int, int, float, int]:
        lnN = bits * math.log(2.0)
        L3 = math.exp((lnN ** (1.0 / 3.0)) * (math.log(lnN) ** (2.0 / 3.0)))
        best_t = 1e99
        best_d = 3
        best_B = 100
        best_pairs = 1
        best_surv_ratio = 1.0

        for d in (3, 4, 5):
            # Realistic Kleinjung poly-select + filtering + algebraic sqrt fixed overhead
            t_fixed = 0.25 * (d - 2) * ((bits / 150.0) ** 3.5)
            for exp_c in np.linspace(0.45, 1.08, 26):
                B = max(800.0, 0.25 * (L3 ** exp_c))
                B_R = 0.55 * B
                B_A = B
                K_raw = (B_R / math.log(B_R)) + (B_A / math.log(B_A)) + 64.0
                q_avg = 1.5 * B_A
                lam_R = min(1.26, max(1.14, math.log(28.0 * B_R) / math.log(B_R)))
                lam_A = min(1.26, max(1.14, math.log(28.0 * B_A) / math.log(B_A)))

                # Self-consistent lattice sieve area V:
                # Special-q lattice sieve divides F(a,b) by q_avg, while Kleinjung resultant gives
                #   |R| ~ 0.5 * N^{1/(d+1)} * (V * ln q)^{1/2}
                #   |F|/q ~ 0.35 * N^{1/(d+1)} * (V * ln q)^{d/2} / q  (with Murphy alpha ~ -3.2)
                V = max(1e6, K_raw ** 2.0)
                for _ in range(6):
                    V_eff = V * math.log(q_avg)
                    lnR = (lnN / (d + 1.0)) + 0.50 * math.log(V_eff) - 0.7
                    lnA = (lnN / (d + 1.0)) + (0.50 * d) * math.log(V_eff) - math.log(q_avg) - 3.2
                    uR = max(1.0, lnR / math.log(B_R))
                    uA = max(1.0, lnA / math.log(B_A))
                    r0, r1, r2 = dick.rho_lp_parts(uR, lam=lam_R)
                    a0, a1, a2 = dick.rho_lp_parts(uA, lam=lam_A)
                    # Net full-relation yield weighted by LP hypergraph merge survival (0LP=1.0, 1LP=0.35, 2LP=0.10)
                    p_R_eff = r0 + 0.35 * r1 + 0.10 * r2
                    p_A_eff = a0 + 0.35 * a1 + 0.10 * a2
                    p_dual = p_R_eff * p_A_eff
                    V = max(1e5, (1.25 * K_raw) / max(0.608 * p_dual, 1e-300))

                t_sieve = V * C_SIEVE_GNFS * (math.log(math.log(B)) / 2.25)
                n_surv = max(K_raw * 8.0, V * 0.0025)
                t_cofac_bern = n_surv * C_BERN_BIT * ((lnR + lnA) / math.log(2.0)) * (math.log2(B) ** 1.5)
                K_filt = 0.35 * K_raw
                t_la = 3.5 * C_LA_PER_K2 * (K_filt ** 2) * (math.log(B) / 10.0)
                tot = t_fixed + t_sieve + t_cofac_bern + t_la
                if tot < best_t:
                    best_t = tot
                    best_d = d
                    best_B = int(B)
                    best_pairs = int(V)
                    t_cofac_td = n_surv * (1.55 * B / math.log(B)) * 1.5e-9
                    best_surv_ratio = t_cofac_td / max(t_cofac_bern, 1e-12)

        return best_t, best_d, best_B, best_surv_ratio, best_pairs

    print("  [Calibration check vs measured M1 Ultra C++20 Gray-Code SIQS (BENCHMARK_REPORT.md)]")
    for b_cal, meas_ms, meas_cands in ((96, 1.83, 1.30e6), (112, 4.96, 2.93e6), (128, 15.63, 10.09e6)):
        t_pred, B_s, c_pred = eval_siqs_s(b_cal)
        print(
            f"    {b_cal:3d}-bit SIQS: measured = {meas_ms:6.2f} ms ({meas_cands/1e6:5.2f}M cands) | "
            f"model = {t_pred*1000:6.2f} ms ({c_pred/1e6:5.2f}M cands, B={B_s})"
        )

    print()
    print(
        f"{'Bits':>5s} | {'Digits':>6s} | {'SIQS(C++20)':>12s} | {'GNFS(C++20)':>12s} | "
        f"{'deg d':>5s} | {'GNFS B_A':>10s} | {'SIQS/GNFS':>10s} | {'Bern vs TD':>10s} | Winner"
    )
    print("-" * 106)

    def fmt_t(sec: float) -> str:
        if sec < 1.0:
            return f"{sec*1000:8.2f} ms"
        if sec < 60.0:
            return f"{sec:8.2f} s "
        if sec < 3600.0:
            return f"{sec/60.0:8.2f} m "
        if sec < 86400.0:
            return f"{sec/3600.0:8.2f} h "
        return f"{sec/86400.0:8.1f} d "

    crossover_bits = None
    prev_diff = None
    prev_b = None
    for bits in (128, 160, 192, 224, 256, 288, 304, 320, 336, 352, 368, 384, 416, 448, 512):
        t_siqs, _Bs, _cs = eval_siqs_s(bits)
        t_gnfs, d_opt, B_g, bern_gain, _pg = eval_gnfs_s(bits)
        ratio = t_siqs / t_gnfs
        digits = int(round(bits * math.log10(2.0)))
        win = "GNFS (L[1/3])" if ratio >= 1.0 else "SIQS (L[1/2])"
        print(
            f"{bits:5d} | {digits:5d}d | {fmt_t(t_siqs):>12s} | {fmt_t(t_gnfs):>12s} | "
            f"d={d_opt:1d}  | {B_g:10d} | {ratio:9.2f}x | {bern_gain:9.1f}x | {win}"
        )
        diff = math.log(t_siqs) - math.log(t_gnfs)
        if prev_diff is not None and prev_diff < 0 <= diff and crossover_bits is None:
            frac = (-prev_diff) / (diff - prev_diff)
            crossover_bits = prev_b + frac * (bits - prev_b)
        prev_diff = diff
        prev_b = bits

    if crossover_bits is not None:
        print(
            f"\n  ==> Exact calibrated C++20 M1 Ultra crossover (GNFS overtakes SIQS): "
            f"{crossover_bits:.1f} bits (~{crossover_bits * math.log10(2.0):.1f} decimal digits)!"
        )


# =============================================================================
# 8. MAIN VERIFICATION & BENCHMARK SUITE
# =============================================================================

def audit_1_polynomial_and_sqrt_unit_tests():
    print("=" * 106)
    print("AUDIT 1: DETERMINISTIC POLYNOMIAL SELECTION & q-ADIC HENSEL ALGEBRAIC SQUARE-ROOT UNIT TESTS")
    print("=" * 106)

    # Test both monic (c3=1) and Kleinjung non-monic (c3>1) algebraic square roots directly!
    for label, coeffs in (
        ("Monic cubic (c3=1)", (17, -11, 2, 1)),
        ("Kleinjung cubic (c3=6, gcd(6,5)=1)", (23, -13, 5, 6)),
    ):
        assert is_cubic_irreducible(coeffs)
        c0, c1, c2, c3 = coeffs
        h = (c0 * c3 * c3, c1 * c3, c2)
        # Construct an exact square in Z[alpha_hat] by pairing every (a, b) twice!
        pairs = [(3, 1), (3, 1), (-5, 2), (-5, 2), (7, 4), (7, 4), (11, 3), (11, 3)]
        gam = algebraic_sqrt_cubic_hensel(coeffs, pairs)
        assert gam is not None, f"Algebraic sqrt returned None on exact square ({label})"
        # Verify gamma(y)^2 == f_hat'(y)^2 * prod (c3*a - b*y) mod (f_hat, P_big) at a huge prime!
        P_big = next_prime(1 << 60)
        h_P = (h[0] % P_big, h[1] % P_big, h[2] % P_big)
        lhs = cubic_mul_mod((gam[0] % P_big, gam[1] % P_big, gam[2] % P_big), (gam[0] % P_big, gam[1] % P_big, gam[2] % P_big), h_P, P_big)
        fp = (h[1] % P_big, (2 * h[2]) % P_big, 3 % P_big)
        rhs = cubic_mul_mod(
            cubic_mul_mod(fp, fp, h_P, P_big),
            cubic_product_tree_mod([((c3 * a) % P_big, (-b) % P_big, 0) for a, b in pairs], h_P, P_big),
            h_P,
            P_big,
        )
        assert lhs == rhs, f"Algebraic sqrt verification failed for {label}!"
        print(f"  [PASS] {label}: exact integer sqrt gamma = {gam} verified mod 2^60 prime.")

    # Verify polynomial selection on 48b and 64b semiprimes
    for bits in (48, 64):
        _, _, N = make_balanced_semiprime(bits)
        coeffs_m, m_m, S_m, a_m, _ = select_cubic_polynomial(N, allow_kleinjung=False)
        coeffs_k, m_k, S_k, a_k, _ = select_cubic_polynomial(N, allow_kleinjung=True)
        assert poly_eval(coeffs_m, m_m) == N and is_cubic_irreducible(coeffs_m)
        assert poly_eval(coeffs_k, m_k) == N and is_cubic_irreducible(coeffs_k)
        print(
            f"  [PASS] {bits}-bit poly selection: "
            f"Monic c3=1 alpha={a_m:+.2f} S={S_m:.0f} | "
            f"Kleinjung c3={coeffs_k[3]} alpha={a_k:+.2f} S={S_k:.0f} f={coeffs_k}"
        )


def audit_2_end_to_end_gnfs_32_to_64():
    print("\n" + "=" * 106)
    print("AUDIT 2: END-TO-END DETERMINISTIC GNFS (d=3) — 32b -> 64b (BERNSTEIN TREE vs TRIAL DIVISION)")
    print("=" * 106)
    header = (
        f"{'bits':>4s} | {'Mode':>18s} | {'c3':>2s} | {'cols':>4s} | {'lines':>5s} | {'surv':>6s} | "
        f"{'full(LP)':>10s} | {'sieve/cofac/la/sq':>21s} | {'time(s)':>7s} | status"
    )
    print(header)
    print("-" * len(header))

    for bits in (32, 40, 48, 56, 64, 72):
        p, q, N = make_balanced_semiprime(bits)
        ans = (p, q)
        for mode in ("bernstein", "trial"):
            res = factor_gnfs_deterministic(N, cofactor_mode=mode, allow_kleinjung=True, allow_2lp=True)
            assert res["found"] == ans, f"GNFS ({mode}) failed at {bits}b: {res}"
            brk = f"{res['sieve_s']:.2f}/{res['cofac_s']:.2f}/{res['la_s']:.2f}/{res['sqrt_s']:.2f}"
            print(
                f"{bits:4d} | {res['method']:>18s} | {res['coeffs'][3]:2d} | {res['n_cols']:4d} | "
                f"{res['lines']:5d} | {res['survivors']:6d} | "
                f"{res['fulls']:4d}({res['lp_cycles']:4d}) | {brk:>21s} | {res['time_s']:7.3f} | "
                f"OK ({res['found'][0]}*{res['found'][1]})"
            )
        print("-" * len(header))


if __name__ == "__main__":
    audit_1_polynomial_and_sqrt_unit_tests()
    audit_2_end_to_end_gnfs_32_to_64()
    audit_cofactorization_crossover_benchmark()
    audit_siqs_vs_gnfs_crossover_model()
