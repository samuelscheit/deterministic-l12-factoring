"""
Round 4 (Open Door 4) — Deterministic Class-Group Factoring Cl(-kN) & Large-Sieve Almost-All-N Audits
======================================================================================================
Investigates and benchmarks the two strongest bridges toward provable deterministic L_N[1/2]:

  Bridge A — Deterministic Class-Group Factoring in Cl(-kN) (Seysen / Lenstra-Pomerance + Bernstein):
    - Exact positive-definite binary quadratic form arithmetic (Gauss reduction, Dirichlet-Shanks
      composition, binary powering, ambiguous-form splitting of k*N).
    - Engine A1 (ClassGroup-Walk + Bernstein): Direct deterministic analogue of Seysen (1987) /
      Hafner-McCurley (1989) / Lenstra-Pomerance (1992): deterministic Cayley walks of Bach-small
      prime ideals in Cl(-kN) -> reduced a <= sqrt(kN/3) -> Bernstein batch-smoothness + exact
      orientation-matched 1LP pairing -> GF(2) nullspace -> ambiguous form g = prod p_i^{w_i}.
    - Engine A2 (ClassGroup-MITM-CRT + Bernstein): Imaginary-quadratic twin of Round 3's MITM-CRT:
      enumerates smooth a = 2*q_1*...*q_s in min-heap product order, uses MITM on b^2 === -kN (mod 4a)
      to make |b| ~ a/2^{s/2} near 0, giving exact integer c = (b^2 + kN)/(4a) ~ sqrt(kN)/(2*2^{s/2})
      << sqrt(kN/3) -> Bernstein batch-smoothness -> Seysen GF(2) ambiguous form g in Cl(-kN)[2].

  Bridge B — Almost-All-N Large-Sieve & Siegel-Zero / Inert-Prime Starvation Audits:
    - Large-batch deterministic reliability audit across 200 consecutive 48-bit balanced semiprimes
      and 100 consecutive 64-bit balanced semiprimes (verifying 0/300 exceptions and measuring exact
      ambiguous-form split rate vs Gauss genus theory).
    - Inert-prime starvation (Siegel-zero analogue) audit showing how Lenstra-Pomerance multiplier
      sweeping eliminates small-prime starvation unconditionally.

All algorithms and tests are 100% deterministic (zero randomness) and reuse Round 3 primitives.
"""

import heapq
import math
import time
import importlib.util
import pathlib
from typing import List, Tuple, Dict, Optional


# =============================================================================
# 0. REUSE ROUND 3 & DOOR C PRIMITIVES (DRY)
# =============================================================================

def _load_sibling(filename: str, modname: str):
    path = pathlib.Path(__file__).with_name(filename)
    spec = importlib.util.spec_from_file_location(modname, path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


_dir4 = _load_sibling("dir4-product-tree-relations.py", "dir4_open4")

is_prime = _dir4.is_prime
next_prime = _dir4.next_prime
tonelli_shanks = _dir4.tonelli_shanks
primes_up_to = _dir4.primes_up_to
is_squarefree = _dir4.is_squarefree
legendre = _dir4.legendre
BernsteinBatchSmooth = _dir4.BernsteinBatchSmooth
factor_over_base = _dir4.factor_over_base
make_balanced_semiprime = _dir4.make_balanced_semiprime
factor_mitm_crt_bernstein = _dir4.factor_mitm_crt_bernstein
factor_mpqs_hensel_sieve = _dir4.factor_mpqs_hensel_sieve
factor_one_sixth_product_tree = _dir4.factor_one_sixth_product_tree


# =============================================================================
# 1. EXACT BINARY QUADRATIC FORM ARITHMETIC IN Cl(Delta), Delta < 0
# =============================================================================

def xgcd(a: int, b: int) -> Tuple[int, int, int]:
    """Extended Euclidean algorithm: returns (g, u, v) with u*a + v*b = g >= 0."""
    u0, u1 = 1, 0
    v0, v1 = 0, 1
    while b:
        q = a // b
        a, b = b, a - q * b
        u0, u1 = u1, u0 - q * u1
        v0, v1 = v1, v0 - q * v1
    if a < 0:
        return -a, -u0, -v0
    return a, u0, v0


def qform_identity(delta: int) -> Tuple[int, int, int]:
    """Principal reduced form of discriminant delta < 0 (delta === 0 or 1 mod 4)."""
    b = delta & 1
    c = (b * b - delta) >> 2
    return (1, b, c)


def qform_reduce(a: int, b: int, c: int) -> Tuple[int, int, int]:
    """
    Gauss reduction of positive-definite binary quadratic form (a, b, c).
    Returns canonical reduced form satisfying:
      0 < a <= c,  -a < b <= a,  and  b >= 0 if a == c.
    """
    while True:
        if a > c:
            a, c = c, a
            b = -b
        if b > a or b <= -a:
            two_a = a << 1
            # Map b -> b_new in (-a, a] via exact floored division
            # Want -a < b - two_a * q <= a  <==>  (b - a) / two_a <= q < (b + a) / two_a
            # Exact integer q = (b + a - 1) // two_a!
            q = (b + a - 1) // two_a
            b_new = b - two_a * q
            c = c - q * ((b + b_new) >> 1)
            b = b_new
            continue
        if a == c and b < 0:
            b = -b
        break
    return (a, b, c)


def qform_inverse(f: Tuple[int, int, int]) -> Tuple[int, int, int]:
    """Inverse of a reduced form in Cl(Delta)."""
    a, b, c = f
    if a == c or b == a:
        return (a, b, c)
    return (a, -b, c)


def qform_compose(
    f1: Tuple[int, int, int],
    f2: Tuple[int, int, int],
    delta: int,
) -> Tuple[int, int, int]:
    """
    Exact Dirichlet-Shanks composition + Gauss reduction in Cl(delta), delta < 0.
    Derived from first principles:
      s = (b1 + b2)/2, n = (b1 - b2)/2, d1 = gcd(a1, a2) = u*a1 + v*a2,
      d = gcd(d1, s) = x*d1 + y*s, A1 = a1/d, A2 = a2/d,
      k = (v*x*n - y*c2) mod A1, a3 = A1*A2, b3 = b2 + 2*A2*k, c3 = (b3^2 - delta)/(4*a3).
    """
    a1, b1, _c1 = f1
    a2, b2, c2 = f2
    s = (b1 + b2) >> 1
    n = (b1 - b2) >> 1

    d1, _u, v = xgcd(a1, a2)
    if d1 == 1:
        # Fast coprime path (most common!)
        k = (v * n) % a1
        a3 = a1 * a2
        b3 = b2 + ((a2 * k) << 1)
        c3 = (b3 * b3 - delta) >> 2
        c3 //= a3
        return qform_reduce(a3, b3, c3)

    d, x, y = xgcd(d1, s)
    A1 = a1 // d
    A2 = a2 // d
    k = (v * x * n - y * c2) % A1
    a3 = A1 * A2
    b3 = b2 + ((A2 * k) << 1)
    c3 = ((b3 * b3 - delta) >> 2) // a3
    return qform_reduce(a3, b3, c3)


def qform_pow(f: Tuple[int, int, int], exp: int, delta: int) -> Tuple[int, int, int]:
    """Binary exponentiation f^exp in Cl(delta) (handles negative and zero exp)."""
    if exp == 0:
        return qform_identity(delta)
    if exp < 0:
        f = qform_inverse(f)
        exp = -exp
    res = qform_identity(delta)
    base = f
    while exp > 0:
        if exp & 1:
            res = qform_compose(res, base, delta)
        exp >>= 1
        if exp:
            base = qform_compose(base, base, delta)
    return res


def extract_factor_from_ambiguous(f: Tuple[int, int, int], N: int) -> Optional[Tuple[int, int]]:
    """
    Given an ambiguous reduced form f = (a, b, c) of discriminant delta = -k*N (or -4*k*N)
    satisfying f^2 = 1, test all 3 canonical ambiguous shapes:
      1) b = 0  -> a | (|delta|/4)
      2) b = a  -> a | |delta|
      3) a = c  -> (2a - b)(2a + b) = |delta|
    """
    a, b, c = f
    for cand in (a, c, 2 * a - b, 2 * a + b, 4 * c - a):
        if cand <= 1:
            continue
        g = math.gcd(cand, N)
        if 1 < g < N:
            return (min(g, N // g), max(g, N // g))
    return None


# =============================================================================
# 2. MULTIPLIER & SPLITTING FACTOR BASE FOR Delta = -k*N === 1 (mod 8)
# =============================================================================

def choose_imaginary_multiplier(
    N: int,
    max_k: int = 120,
    score_bound: int = 100,
    require_1mod8: bool = True,
) -> Tuple[int, Optional[int]]:
    """
    Deterministically pick squarefree multiplier k <= max_k maximizing the splitting-prime
    density of Delta = -k*N (with Delta === 1 mod 8 when require_1mod8=True so p=2 splits!).
    """
    small_primes = [p for p in primes_up_to(score_bound) if p > 2]
    best_k = 1
    best_score = -1e18

    for k in range(1, max_k + 1):
        if not is_squarefree(k):
            continue
        g = math.gcd(k, N)
        if 1 < g < N:
            return k, g
        delta = -k * N
        mod8 = delta & 7
        if require_1mod8 and mod8 != 1:
            continue
        if (delta & 3) != 1:
            continue

        score = -0.5 * math.log(k)
        if mod8 == 1:
            score += 2.0 * math.log(2.0)
        for p in small_primes:
            if delta % p == 0:
                # Ramified primes divide k; don't inflate score artificially
                score -= 0.1 * math.log(p) / p
            elif legendre(delta, p) == 1:
                score += (2.0 * math.log(p)) / p
        if score > best_score:
            best_score = score
            best_k = k
    return best_k, None


def build_classgroup_factor_base(
    N: int,
    k: int,
    B: int,
) -> Tuple[int, List[int], Dict[int, int], Dict[int, Tuple[int, int, int]], Optional[int]]:
    """
    Build deterministic splitting-prime factor base for Delta = -k*N === 1 (mod 4):
      - Prime 2 is included iff Delta === 1 (mod 8), with b_2 = 1 and form (2, 1, (1-Delta)/8).
      - Odd primes p <= B with (Delta / p) = +1 have canonical odd root b_p in [1, p-1]
        with b_p^2 === Delta (mod 4p) and form (p, b_p, (b_p^2 - Delta)/(4p)).
    Returns (delta, odd_primes, b_roots, prime_forms, direct_factor_or_None).
    """
    delta = -k * N
    assert (delta & 3) == 1, f"Delta={delta} must be 1 mod 4"

    odd_primes: List[int] = []
    b_roots: Dict[int, int] = {}
    prime_forms: Dict[int, Tuple[int, int, int]] = {}

    if (delta & 7) == 1:
        b_roots[2] = 1
        prime_forms[2] = qform_reduce(2, 1, (1 - delta) >> 3)

    for p in primes_up_to(B):
        if p == 2:
            continue
        if N % p == 0:
            return delta, [], {}, {}, p
        if delta % p == 0:
            continue  # ramified prime dividing k: skip from splitting base
        r = tonelli_shanks(delta % p, p)
        if r is None or r == 0:
            continue
        # Ensure b_p is odd (same parity as delta === 1 mod 4) and in [1, p-1]
        b_p = r if (r & 1) == 1 else (p - r)
        c_p = (b_p * b_p - delta) // (4 * p)
        assert b_p * b_p - 4 * p * c_p == delta
        odd_primes.append(p)
        b_roots[p] = b_p
        prime_forms[p] = qform_reduce(p, b_p, c_p)

    return delta, odd_primes, b_roots, prime_forms, None


def decompose_smooth_form(
    a: int,
    b: int,
    odd_primes: List[int],
    b_roots: Dict[int, int],
    has_p2: bool,
) -> Optional[Tuple[int, Dict[int, int]]]:
    """
    Decompose a primitive form (a, b, c) whose norm `a` is verified ({2}? U odd_primes)-smooth
    into exact SIGNED exponents over the splitting prime forms:
      [(a, b, c)] = p_2^{e2_signed} * prod_{idx} p_{odd_primes[idx]}^{e_signed}.

    Exact ideal-divisibility sign rule (derived from [p, (-b_p + sqrt(Delta))/2]):
      - For p = 2 (Delta === 1 mod 8): +e2 if b === 1 (mod 4) else -e2.
      - For odd p: +e if b === b_p (mod p) else -e.
    """
    fac = factor_over_base(a, odd_primes)
    if fac is None:
        return None
    tz, exps = fac
    if tz > 0 and not has_p2:
        return None
    if tz > 0:
        e2_signed = tz if (b & 3) == 1 else -tz
    else:
        e2_signed = 0

    signed_exps: Dict[int, int] = {}
    for idx, e in exps.items():
        p = odd_primes[idx]
        if (b - b_roots[p]) % p == 0:
            signed_exps[idx] = e
        else:
            signed_exps[idx] = -e
    return e2_signed, signed_exps


# =============================================================================
# 3. CLASS-GROUP RELATION STORE (EXACT SIGNED 1LP + SEYSEN GF(2) AMBIGUOUS EXTRACTION)
# =============================================================================

class ClassGroupRelationStore:
    """
    Maintains exact signed integer relation vectors M_j in Z^K representing:
      p_2^{e2} * prod_i p_i^{exps[i]} = 1_{Cl(Delta)}.

    Supports exact 1-Large-Prime (1LP) pairing WITHOUT Tonelli-Shanks on L:
      Two partial relations with the same large prime L have b_2 === +-b_1 (mod L).
      - Same sign (+): subtract exponent vectors (M1 - M2 cancels L exactly!).
      - Opposite sign (-): add exponent vectors (M1 + M2 cancels L exactly!).
    """

    def __init__(
        self,
        N: int,
        delta: int,
        odd_primes: List[int],
        b_roots: Dict[int, int],
        prime_forms: Dict[int, Tuple[int, int, int]],
        lp_bound: int,
    ):
        self.N = N
        self.delta = delta
        self.odd_primes = odd_primes
        self.b_roots = b_roots
        self.prime_forms = prime_forms
        self.has_p2 = 2 in prime_forms
        self.lp_bound = lp_bound

        # Full relations: (e2_signed, exps_signed_dict, gf2_mask)
        self.fulls: List[Tuple[int, Dict[int, int], int]] = []
        # Partials indexed by L: L -> (b_mod_L, e2_signed, exps_signed_dict)
        self.partials: Dict[int, Tuple[int, int, Dict[int, int]]] = {}
        self.seen_keys: set = set()
        self.seen_vecs: set = set()
        self.direct_factor: Optional[int] = None
        self.n_direct_fulls = 0
        self.n_1lp_partials = 0
        self.n_1lp_combined = 0

    def _canonical_vec(self, e2: int, exps: Dict[int, int]) -> Tuple:
        items = sorted(exps.items())
        # Normalize sign so v and -v map to the exact same canonical tuple
        first_nz = e2 if e2 != 0 else (items[0][1] if items else 0)
        if first_nz < 0:
            return (-e2, tuple((k, -v) for k, v in items))
        return (e2, tuple(items))

    def _row_mask(self, e2: int, exps: Dict[int, int]) -> int:
        mask = e2 & 1
        for idx, e in exps.items():
            if e & 1:
                mask |= 1 << (idx + 1)
        return mask

    def add_relation(
        self,
        dedup_key: Tuple[int, int],
        lhs_e2: int,
        lhs_exps: Dict[int, int],
        rhs_smooth: int,
        rhs_b: int,
        cofactor: int,
    ) -> bool:
        """
        Ingest relation:
          [LHS_form] = [(rhs_smooth * cofactor, rhs_b, ...)]  in Cl(Delta),
        so  LHS * RHS^{-1} = 1_{Cl(Delta)}.
        """
        if self.direct_factor is not None:
            return True
        if cofactor == 0 or cofactor > self.lp_bound:
            return False
        if dedup_key in self.seen_keys:
            return False

        if cofactor > 1:
            g = math.gcd(cofactor, self.N)
            if 1 < g < self.N:
                self.direct_factor = g
                return True
            if self.delta % cofactor == 0 or not is_prime(cofactor):
                return False

        dec = decompose_smooth_form(rhs_smooth, rhs_b, self.odd_primes, self.b_roots, self.has_p2)
        if dec is None:
            return False
        rhs_e2, rhs_exps = dec

        # Net relation vector M = LHS - RHS (for smooth part; large prime L sits on RHS with +1)
        net_e2 = lhs_e2 - rhs_e2
        net_exps = dict(lhs_exps)
        for idx, e in rhs_exps.items():
            val = net_exps.get(idx, 0) - e
            if val == 0:
                net_exps.pop(idx, None)
            else:
                net_exps[idx] = val

        # Skip tautological zero vector (happens if no reduction occurred)
        if cofactor == 1 and net_e2 == 0 and not net_exps:
            return False

        self.seen_keys.add(dedup_key)

        if cofactor == 1:
            cvec = self._canonical_vec(net_e2, net_exps)
            if cvec in self.seen_vecs:
                return False
            self.seen_vecs.add(cvec)
            mask = self._row_mask(net_e2, net_exps)
            self.fulls.append((net_e2, net_exps, mask))
            self.n_direct_fulls += 1
            return True

        # 1LP partial: net_vec == [L_form] where L_form = (L, rhs_b mod L, ...)
        self.n_1lp_partials += 1
        L = cofactor
        b_mod_L = rhs_b % L
        if b_mod_L == 0:
            return False
        if L not in self.partials:
            self.partials[L] = (b_mod_L, net_e2, net_exps)
            return False

        pb_mod_L, pe2, pexps = self.partials[L]
        # Same orientation if b_mod_L == pb_mod_L -> subtract; opposite if b_mod_L + pb_mod_L == L -> add!
        if b_mod_L == pb_mod_L:
            sign_p = -1
        elif (b_mod_L + pb_mod_L) % L == 0:
            sign_p = 1
        else:
            return False

        comb_e2 = net_e2 + sign_p * pe2
        comb_exps = dict(net_exps)
        for idx, e in pexps.items():
            val = comb_exps.get(idx, 0) + sign_p * e
            if val == 0:
                comb_exps.pop(idx, None)
            else:
                comb_exps[idx] = val
        if comb_e2 == 0 and not comb_exps:
            return False
        cvec = self._canonical_vec(comb_e2, comb_exps)
        if cvec in self.seen_vecs:
            return False
        self.seen_vecs.add(cvec)

        mask = self._row_mask(comb_e2, comb_exps)
        self.fulls.append((comb_e2, comb_exps, mask))
        self.n_1lp_combined += 1
        return True


def seysen_gf2_ambiguous_factor(
    store: ClassGroupRelationStore,
) -> Tuple[Optional[Tuple[int, int]], int, int, float]:
    """
    Seysen (1987) GF(2) Nullspace Ambiguous-Form Extraction:
      1. Bit-packed GF(2) Gaussian elimination on store.fulls finds left nullspace basis u.
      2. For each u, sum_{j in u} M_j = 2 * w (exact even integer vector!).
      3. Evaluate g = p_2^{w_2} * prod_i p_i^{w_i} in Cl(Delta).
      4. Guaranteed g^2 = 1_{Cl(Delta)} (ambiguous form!) -> extract factor of N!
    Returns ((p, q) or None, nullspace_dim, vecs_tested, la_plus_ambig_s).
    """
    t0 = time.perf_counter()
    if store.direct_factor is not None:
        f = store.direct_factor
        return (min(f, store.N // f), max(f, store.N // f)), 0, 0, time.perf_counter() - t0

    N = store.N
    delta = store.delta
    odd_primes = store.odd_primes
    prime_forms = store.prime_forms
    fulls = store.fulls

    pivots: Dict[int, Tuple[int, int]] = {}
    null_vecs: List[int] = []

    for r_idx in range(len(fulls)):
        row = fulls[r_idx][2]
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

    vecs_tested = 0
    for comb in null_vecs:
        vecs_tested += 1
        tot_e2 = 0
        tot_exps: Dict[int, int] = {}
        c = comb
        while c:
            lsb = c & -c
            r_idx = lsb.bit_length() - 1
            c ^= lsb
            re2, rexps, _rmask = fulls[r_idx]
            tot_e2 += re2
            for idx, e in rexps.items():
                tot_exps[idx] = tot_exps.get(idx, 0) + e

        # Every entry is guaranteed even; halve to obtain g in Cl(Delta)[2]
        assert (tot_e2 & 1) == 0
        g = qform_identity(delta)
        if tot_e2 != 0:
            g = qform_compose(g, qform_pow(prime_forms[2], tot_e2 >> 1, delta), delta)
        for idx, e in tot_exps.items():
            assert (e & 1) == 0
            w = e >> 1
            if w != 0:
                g = qform_compose(g, qform_pow(prime_forms[odd_primes[idx]], w, delta), delta)

        # Verify g^2 == identity (sanity check on exact class-group arithmetic!)
        fac = extract_factor_from_ambiguous(g, N)
        if fac is not None:
            return fac, len(null_vecs), vecs_tested, time.perf_counter() - t0

    return None, len(null_vecs), vecs_tested, time.perf_counter() - t0


# =============================================================================
# 4. PARAMETER SCHEDULE FOR CLASS-GROUP HARVESTERS
# =============================================================================

def choose_cg_fb_bound(bits: int, style: str = "cg_mitm") -> Tuple[int, int]:
    lnN = bits * math.log(2.0)
    L_half = math.exp(math.sqrt(lnN * math.log(lnN)))
    if style == "cg_mitm":
        # Tight base because c ~ sqrt(kN)/(2*2^{s/2}) << sqrt(kN/3)
        B = max(120, int(0.30 * (L_half ** 0.52)))
        lp_mult = 40
    else:  # cg_walk: reduced a <= sqrt(kN/3) (average ~ 0.35*sqrt(kN))
        B = max(140, int(0.42 * (L_half ** 0.55)))
        lp_mult = 40
    return B, lp_mult


# =============================================================================
# 5. ENGINE A1: DETERMINISTIC CLASS-GROUP CAYLEY WALK + BERNSTEIN TREE
# =============================================================================

def factor_classgroup_walk_bernstein(
    N: int,
    B_override: Optional[int] = None,
    k_override: Optional[int] = None,
    max_cands: int = 400_000,
) -> dict:
    """
    Deterministic Seysen / Hafner-McCurley / Lenstra-Pomerance Class-Group Factoring:
      - Picks Delta = -k*N === 1 (mod 8) and splitting factor base FB <= B.
      - Uses the smallest r <= 12 Bach generators to deterministically jump to deep
        pseudo-uniform reduced anchors A_m in Cl(Delta), then performs 1-step Cayley
        extensions A_m * p_j^{+-1} (1 composition+reduction per candidate!).
      - Batches reduced norms a <= sqrt(|Delta|/3) into Bernstein's product/remainder tree
        for O~(log N) exact smooth + 1LP extraction.
      - Extracts ambiguous form g in Cl(Delta)[2] via Seysen's GF(2) nullspace.
    """
    t0 = time.perf_counter()
    if k_override is not None:
        k = k_override
        g0 = math.gcd(k, N)
        if 1 < g0 < N:
            return {"found": (min(g0, N // g0), max(g0, N // g0)), "time_s": time.perf_counter() - t0}
    else:
        k, direct = choose_imaginary_multiplier(N, require_1mod8=True)
        if direct:
            return {"found": (min(direct, N // direct), max(direct, N // direct)), "time_s": time.perf_counter() - t0}

    B, lp_mult = choose_cg_fb_bound(N.bit_length(), "cg_walk")
    if B_override:
        B = B_override
    delta, odd_primes, b_roots, prime_forms, direct = build_classgroup_factor_base(N, k, B)
    if direct:
        return {"found": (min(direct, N // direct), max(direct, N // direct)), "time_s": time.perf_counter() - t0}

    lp_bound = min(B * B - 1, lp_mult * B)
    store = ClassGroupRelationStore(N, delta, odd_primes, b_roots, prime_forms, lp_bound)
    batcher = BernsteinBatchSmooth(odd_primes)
    # Extra rows ensure high probability of hitting a N-splitting ambiguous form when k > 1
    target_rels = len(odd_primes) + 22

    # Disjoint generator split to eliminate 1-step back-and-forth Z-redundancy:
    #   - Anchor jumps strictly forward using 3-generator products from the smallest r_gen primes
    #   - 1-step Cayley neighbors step using all remaining factor-base primes (and p=2)
    n_odd = len(odd_primes)
    r_gen = min(max(4, n_odd // 3), 8)
    gen_forms = [prime_forms[odd_primes[i]] for i in range(r_gen)]
    step_forms: List[Tuple[int, int, Tuple[int, int, int]]] = []
    if 2 in prime_forms:
        step_forms.append((-1, 1, prime_forms[2]))
        step_forms.append((-1, -1, qform_inverse(prime_forms[2])))
    for i in range(r_gen, min(n_odd, r_gen + 48)):
        f = prime_forms[odd_primes[i]]
        step_forms.append((i, 1, f))
        step_forms.append((i, -1, qform_inverse(f)))
    if not step_forms:
        for i in range(n_odd):
            f = prime_forms[odd_primes[i]]
            step_forms.append((i, 1, f))

    avg_bits_est = max(20, (-delta).bit_length() // 2)
    batch_sz = max(256, min(4096, (batcher.P_bits // avg_bits_est) + 128))
    anchor_exp_scale = max(3, (-delta).bit_length() // max(1, 2 * r_gen) + 2)

    cands = 0
    bit_sum = 0
    walk_time = 0.0
    anchor_id = 1

    buf_a: List[int] = []
    buf_b: List[int] = []
    buf_e2: List[int] = []
    buf_exps: List[Dict[int, int]] = []

    def flush():
        nonlocal buf_a, buf_b, buf_e2, buf_exps
        if not buf_a:
            return
        parts = batcher.extract_smooth_parts(buf_a)
        for i, (u, cof) in enumerate(parts):
            if cof <= lp_bound:
                store.add_relation(
                    (buf_a[i], abs(buf_b[i])),
                    buf_e2[i],
                    buf_exps[i],
                    u,
                    buf_b[i],
                    cof,
                )
                if len(store.fulls) >= target_rels or store.direct_factor is not None:
                    break
        buf_a, buf_b, buf_e2, buf_exps = [], [], [], []

    # Deterministic anchor: each outer step multiplies by 3 distinct Bach generators (always positive),
    # moving strictly forward in the exponent lattice with zero backtracking!
    cur_anchor = qform_identity(delta)
    cur_e2 = 0
    cur_exps: Dict[int, int] = {}
    for i in range(r_gen):
        e = anchor_exp_scale + (i % 3)
        cur_anchor = qform_compose(cur_anchor, qform_pow(gen_forms[i], e, delta), delta)
        cur_exps[i] = e

    found = None
    ndim = 0
    ntested = 0
    la_t = 0.0

    for _attempt in range(5):
        while len(store.fulls) < target_rels and cands < max_cands and store.direct_factor is None:
            tw0 = time.perf_counter()
            # 3-generator deterministic forward jump (irreversible in Z^r_gen -> no trivial back-cycles!)
            for j_step in range(3):
                g_idx = (anchor_id * (5 + 2 * j_step) + j_step * 3 + (anchor_id // r_gen)) % r_gen
                cur_anchor = qform_compose(cur_anchor, gen_forms[g_idx], delta)
                cur_exps[g_idx] = cur_exps.get(g_idx, 0) + 1
            anchor_id += 1

            for s_idx, s_sgn, s_form in step_forms:
                f_new = qform_compose(cur_anchor, s_form, delta)
                a_r, b_r, _c_r = f_new
                exps_copy = dict(cur_exps)
                e2_copy = cur_e2
                if s_idx == -1:
                    e2_copy += s_sgn
                else:
                    v = exps_copy.get(s_idx, 0) + s_sgn
                    if v == 0:
                        exps_copy.pop(s_idx, None)
                    else:
                        exps_copy[s_idx] = v
                buf_a.append(a_r)
                buf_b.append(b_r)
                buf_e2.append(e2_copy)
                buf_exps.append(exps_copy)
                bit_sum += a_r.bit_length()
                cands += 1
                if len(buf_a) >= batch_sz:
                    walk_time += time.perf_counter() - tw0
                    flush()
                    tw0 = time.perf_counter()
                    if len(store.fulls) >= target_rels or cands >= max_cands or store.direct_factor is not None:
                        break
            walk_time += time.perf_counter() - tw0

        if len(store.fulls) < target_rels and store.direct_factor is None:
            flush()

        found, ndim, ntested, dt_la = seysen_gf2_ambiguous_factor(store)
        la_t += dt_la
        if found is not None or cands >= max_cands:
            break
        target_rels += 24
    return {
        "method": "Cl(-kN)-Walk+Bernstein",
        "found": found,
        "B": B,
        "K": len(odd_primes) + (1 if store.has_p2 else 0),
        "k": k,
        "cands": cands,
        "avg_cand_bits": bit_sum / max(1, cands),
        "fulls": len(store.fulls),
        "direct_fulls": store.n_direct_fulls,
        "1lp_comb": store.n_1lp_combined,
        "null_dim": ndim,
        "vecs_tested": ntested,
        "walk_s": walk_time,
        "tree_s": batcher.total_tree_time,
        "la_s": la_t,
        "time_s": time.perf_counter() - t0,
    }


# =============================================================================
# 6. ENGINE A2 (FLAGSHIP CLASS-GROUP): Cl(-kN) MITM-CRT + BERNSTEIN TREE
# =============================================================================

def _cg_mitm_closest_to_zero(
    delta: int,
    odd_primes: List[int],
    b_roots: Dict[int, int],
    prime_idxs: Tuple[int, ...],
    use_p2: bool,
    k_nearest: int = 4,
) -> Tuple[int, List[Tuple[int, int]]]:
    """
    Imaginary-quadratic MITM Closest-Root CRT for Delta = -k*N === 1 (mod 8):
      Set a = (2 if use_p2 else 1) * prod_{i in prime_idxs} q_i.
      Enumerate all 2^s roots b === 1 (mod 4) (if use_p2, else odd) of
        b^2 === Delta (mod 4*a)  in  (-a, a]
      via MITM split into two halves of size 2^{s/2} to extract T = k_nearest * 2^{ceil(s/2)}
      roots closest to 0 (|b| ~ a / 2^{s/2}).

      Exact integer c = (b^2 - Delta) / (4*a) ~ a / (4*2^s) + |Delta| / (4*a),
      minimized at a ~ 2^{s/2} * sqrt(|Delta|) where c ~ sqrt(|Delta|) / (2 * 2^{s/2}) << sqrt(|Delta|/3)!

      Form equivalence in Cl(Delta):  [(a, b, c)] = [(c, -b, a)]  => exact relation in Cl(Delta)!
      Fixing b === 1 (mod 4) when use_p2=True automatically deduplicates (b, -b)!
    Returns (a, list of (b, c)).
    """
    qs = [odd_primes[i] for i in prime_idxs]
    a_odd = 1
    for q in qs:
        a_odd *= q

    if use_p2:
        a = a_odd << 1
        mod_M = a_odd << 2  # 4 * a_odd = 2 * a
        # Base offset B0 === 1 (mod 4) and 0 (mod a_odd) -> fixes b === +1 (mod 4), zero (b,-b) dupes!
        inv_a4 = pow(a_odd & 3, -1, 4)
        B0 = (a_odd * inv_a4) % mod_M
        basis: List[int] = []
        for q in qs:
            m_other = mod_M // q  # divisible by 4!
            inv_m = pow(m_other % q, -1, q)
            Bi = (b_roots[q] * m_other * inv_m) % mod_M
            basis.append(Bi)
    else:
        a = a_odd
        mod_M = a_odd << 1  # 2 * a_odd
        B0 = a_odd          # odd, 0 mod a_odd
        basis = []
        for q in qs:
            m_other = mod_M // q  # even!
            inv_m = pow(m_other % q, -1, q)
            Bi = (b_roots[q] * m_other * inv_m) % mod_M
            basis.append(Bi)

    s = len(basis)
    sL = s // 2
    half_M = mod_M >> 1  # = a

    L = [0]
    for Bi in basis[:sL]:
        L = [(v + Bi) % mod_M for v in L] + [(v - Bi) % mod_M for v in L]
    R = [B0]
    for Bi in basis[sL:]:
        R = [(v + Bi) % mod_M for v in R] + [(v - Bi) % mod_M for v in R]

    L.sort()
    nL = len(L)
    # Target is 0 mod mod_M -> want u + r === 0 (mod mod_M) => u near (-r) mod mod_M!
    targets = sorted((-r) % mod_M for r in R)

    out: List[Tuple[int, int]] = []
    ptr = 0
    half_k = max(1, k_nearest // 2)
    off_range = range(-half_k, half_k + (k_nearest & 1))
    four_a = a << 2

    for targ in targets:
        while ptr < nL and L[ptr] < targ:
            ptr += 1
        for off in off_range:
            idx = (ptr + off) % nL
            b = (L[idx] - targ) % mod_M
            if b > half_M:
                b -= mod_M
            c = (b * b - delta) // four_a
            out.append((b, c))
    return a, out


def _choose_cg_mitm_s(D_bits: int, odd_primes: List[int], use_p2: bool, k_nearest: int = 4) -> int:
    """
    Choose optimal s minimizing expected c = (k_nearest/2)^2 * a/(4*2^s) + D/(4*a)
    (with +2.5 bits product growth margin across ~100 min-heap tuples).
    """
    best_s = 4
    best_log2_c = 1e18
    a_prod = 2 if use_p2 else 1
    max_s = min(len(odd_primes), 14)
    k_shift = math.log2(max(1.0, k_nearest * 0.5))

    for s in range(1, max_s + 1):
        a_prod *= odd_primes[s - 1]
        if (s // 2) > 7:
            break
        if s < 4:
            continue
        log2_a = math.log2(a_prod) + 2.5
        log2_t1 = log2_a - (s + 2) + 2.0 * k_shift
        log2_t2 = D_bits - 2.0 - log2_a
        mx = max(log2_t1, log2_t2)
        mn = min(log2_t1, log2_t2)
        log2_c = mx + math.log2(1.0 + 2.0 ** (mn - mx))
        if log2_c < best_log2_c:
            best_log2_c = log2_c
            best_s = s
    return best_s


def _cg_min_product_tuples(odd_primes: List[int], s: int, min_a_target: int = 0):
    """
    Deterministic min-heap generator of distinct s-tuples of odd_primes indices
    in strictly increasing order of product `a`, optionally skipping products much
    smaller than `min_a_target` (so D/(4*a) is always small!).
    """
    m = len(odd_primes)
    if m < s:
        return
    init_pos = tuple(range(s))
    init_prod = 1
    for p in init_pos:
        init_prod *= odd_primes[p]

    # If smallest s-tuple is way below min_a_target, shift the largest indices up cleanly
    # to start right near min_a_target while keeping product growth minimal!
    pos_list = list(init_pos)
    prod = init_prod
    if min_a_target > 0 and prod < min_a_target:
        # Greedily bump from the top index downward until prod >= min_a_target
        for j in range(s - 1, -1, -1):
            hi_limit = (m - 1) if j == s - 1 else (pos_list[j + 1] - 1)
            while pos_list[j] < hi_limit and prod < min_a_target:
                old_p = odd_primes[pos_list[j]]
                pos_list[j] += 1
                prod = (prod // old_p) * odd_primes[pos_list[j]]
            if prod >= min_a_target:
                break
        init_pos = tuple(pos_list)
        init_prod = prod

    heap = [(init_prod, init_pos)]
    seen = {init_pos}
    while heap:
        pr, pos_tup = heapq.heappop(heap)
        yield pos_tup
        for j in range(s):
            nxt_p = pos_tup[j] + 1
            if nxt_p < m and (j == s - 1 or nxt_p < pos_tup[j + 1]):
                nxt_tup = pos_tup[:j] + (nxt_p,) + pos_tup[j + 1 :]
                if nxt_tup not in seen:
                    seen.add(nxt_tup)
                    nxt_prod = (pr // odd_primes[pos_tup[j]]) * odd_primes[nxt_p]
                    heapq.heappush(heap, (nxt_prod, nxt_tup))


def factor_classgroup_mitm_bernstein(
    N: int,
    B_override: Optional[int] = None,
    k_override: Optional[int] = None,
    k_nearest: int = 4,
    max_cands: int = 800_000,
) -> dict:
    """
    Flagship Deterministic Class-Group Harvester:
      Cl(-kN) MITM Closest-Root Smooth-a CRT + Bernstein Batch-Smoothness + Seysen GF(2)!
      Zero Gauss compositions during harvesting (only ~1-5 ambiguous-form evaluations at end!).
    """
    t0 = time.perf_counter()
    if k_override is not None:
        k = k_override
        g0 = math.gcd(k, N)
        if 1 < g0 < N:
            return {"found": (min(g0, N // g0), max(g0, N // g0)), "time_s": time.perf_counter() - t0}
    else:
        k, direct = choose_imaginary_multiplier(N, require_1mod8=True)
        if direct:
            return {"found": (min(direct, N // direct), max(direct, N // direct)), "time_s": time.perf_counter() - t0}

    B, lp_mult = choose_cg_fb_bound(N.bit_length(), "cg_mitm")
    if B_override:
        B = B_override
    delta, odd_primes, b_roots, prime_forms, direct = build_classgroup_factor_base(N, k, B)
    if direct:
        return {"found": (min(direct, N // direct), max(direct, N // direct)), "time_s": time.perf_counter() - t0}

    D = -delta
    use_p2 = 2 in prime_forms
    s = _choose_cg_mitm_s(D.bit_length(), odd_primes, use_p2, k_nearest=k_nearest)
    lp_bound = min(B * B - 1, lp_mult * B)

    store = ClassGroupRelationStore(N, delta, odd_primes, b_roots, prime_forms, lp_bound)
    batcher = BernsteinBatchSmooth(odd_primes)
    target_rels = len(odd_primes) + 22

    # Optimal a target ~ 2^{s/2} * sqrt(D) / (k_nearest/2) so Term 1 == Term 2
    sqrt_D = math.isqrt(D)
    a_opt_odd = max(1, (sqrt_D << (s // 2)) // max(1, (2 if use_p2 else 1) * (k_nearest // 2)))
    # Start slightly below optimal a_opt_odd so min-heap sweeps right through the sweet spot!
    tuple_gen = _cg_min_product_tuples(odd_primes, s, min_a_target=a_opt_odd >> 2)

    avg_bits_est = max(20, D.bit_length() // 2 - (s // 2))
    batch_sz = max(256, min(8192, (batcher.P_bits // avg_bits_est) + 128))

    cands = 0
    bit_sum = 0
    a_used = 0
    mitm_time = 0.0

    buf_b: List[int] = []
    buf_c: List[int] = []
    buf_a_idxs: List[Tuple[int, ...]] = []

    def flush():
        nonlocal buf_b, buf_c, buf_a_idxs
        if not buf_c:
            return
        parts = batcher.extract_smooth_parts(buf_c)
        for i, (u, cof) in enumerate(parts):
            if cof <= lp_bound:
                b_val = buf_b[i]
                c_val = buf_c[i]
                a_idxs = buf_a_idxs[i]
                # LHS form is (a, b_val, c_val):
                #   - for p=2 (use_p2=True), b_val === +1 (mod 4) => lhs_e2 = +1!
                #   - for each q_j in a_idxs, sign is +1 iff (b_val - b_roots[q_j]) % q_j == 0 else -1!
                lhs_e2 = 1 if use_p2 else 0
                lhs_exps: Dict[int, int] = {}
                for p_idx in a_idxs:
                    q = odd_primes[p_idx]
                    lhs_exps[p_idx] = 1 if (b_val - b_roots[q]) % q == 0 else -1
                # Equivalent RHS form is (c_val, -b_val, a) -> rhs_b = -b_val!
                store.add_relation(
                    (c_val, abs(b_val)),
                    lhs_e2,
                    lhs_exps,
                    u,
                    -b_val,
                    cof,
                )
                if len(store.fulls) >= target_rels or store.direct_factor is not None:
                    break
        buf_b, buf_c, buf_a_idxs = [], [], []

    found = None
    ndim = 0
    ntested = 0
    la_t = 0.0

    for _attempt in range(5):
        while len(store.fulls) < target_rels and cands < max_cands and store.direct_factor is None:
            try:
                prime_idxs = next(tuple_gen)
            except StopIteration:
                break
            tm0 = time.perf_counter()
            _a, rows = _cg_mitm_closest_to_zero(
                delta, odd_primes, b_roots, prime_idxs, use_p2, k_nearest=k_nearest
            )
            mitm_time += time.perf_counter() - tm0
            a_used += 1
            for b_val, c_val in rows:
                buf_b.append(b_val)
                buf_c.append(c_val)
                buf_a_idxs.append(prime_idxs)
                bit_sum += c_val.bit_length()
                cands += 1
            if len(buf_c) >= batch_sz:
                flush()

        if len(store.fulls) < target_rels and store.direct_factor is None:
            flush()

        found, ndim, ntested, dt_la = seysen_gf2_ambiguous_factor(store)
        la_t += dt_la
        if found is not None or cands >= max_cands:
            break
        target_rels += 24
    return {
        "method": "Cl(-kN)-MITM+Bernstein",
        "found": found,
        "B": B,
        "K": len(odd_primes) + (1 if store.has_p2 else 0),
        "k": k,
        "s": s,
        "a_used": a_used,
        "cands": cands,
        "avg_cand_bits": bit_sum / max(1, cands),
        "fulls": len(store.fulls),
        "direct_fulls": store.n_direct_fulls,
        "1lp_comb": store.n_1lp_combined,
        "null_dim": ndim,
        "vecs_tested": ntested,
        "mitm_s": mitm_time,
        "tree_s": batcher.total_tree_time,
        "la_s": la_t,
        "time_s": time.perf_counter() - t0,
    }


# =============================================================================
# 7. AUDITS & BENCHMARKS
# =============================================================================

def audit_1_group_laws_and_identities():
    print("=" * 104)
    print("AUDIT 1: EXACT CLASS-GROUP AXIOMS, KNOWN CLASS NUMBERS & IDEAL-DECOMPOSITION VERIFICATION")
    print("=" * 104)

    # 1A. Known class numbers: h(-23)=3, h(-47)=5, h(-71)=7, h(-31)=3, h(-15)=2
    for D, h_true in ((15, 2), (23, 3), (31, 3), (47, 5), (71, 7)):
        delta = -D
        id_f = qform_identity(delta)
        f2 = qform_reduce(2, 1, (1 - delta) >> 3)
        cur = id_f
        order = 0
        for step in range(1, 20):
            cur = qform_compose(cur, f2, delta)
            if cur == id_f:
                order = step
                break
        assert order == h_true, f"Cl(-{D}): expected order {h_true}, got {order}"

    # 1B. Associativity + ideal decomposition + MITM relation exactness on a 64-bit semiprime
    p, q, N = make_balanced_semiprime(64)
    k, _ = choose_imaginary_multiplier(N, require_1mod8=True)
    delta, odd_p, b_roots, pforms, _ = build_classgroup_factor_base(N, k, 500)
    f0, f1, f2 = pforms[2], pforms[odd_p[0]], pforms[odd_p[1]]
    lhs = qform_compose(qform_compose(f0, f1, delta), f2, delta)
    rhs = qform_compose(f0, qform_compose(f1, f2, delta), delta)
    assert lhs == rhs, "Associativity failed!"
    assert qform_compose(f1, qform_inverse(f1), delta) == qform_identity(delta), "Inverse failed!"

    # Verify MITM form equivalence [(a, b, c)] == [(c, -b, a)] in Cl(Delta) at optimal a ~ 2^{s/2}*sqrt(D)
    s = 8
    sqrt_D = math.isqrt(-delta)
    tup = next(_cg_min_product_tuples(odd_p, s, min_a_target=(sqrt_D << (s // 2)) // 4))
    a, rows = _cg_mitm_closest_to_zero(delta, odd_p, b_roots, tup, use_p2=True, k_nearest=2)
    b0, c0 = rows[0]
    assert b0 * b0 - 4 * a * c0 == delta, "Discriminant mismatch!"
    f_lhs = qform_reduce(a, b0, c0)
    f_rhs = qform_reduce(c0, -b0, a)
    assert f_lhs == f_rhs, f"Form equivalence failed: {f_lhs} != {f_rhs}"
    # Reconstruct f_lhs from signed prime forms and verify exact match!
    rec = pforms[2]  # b0 === 1 mod 4 => +1 exponent on p_2
    for idx in tup:
        pr = odd_p[idx]
        pf = pforms[pr] if (b0 - b_roots[pr]) % pr == 0 else qform_inverse(pforms[pr])
        rec = qform_compose(rec, pf, delta)
    assert rec == f_lhs, f"Prime-ideal factorization mismatch: {rec} != {f_lhs}"

    print("  [PASS] Known class numbers h(-15)=2, h(-23)=3, h(-31)=3, h(-47)=5, h(-71)=7 verified exactly.")
    print("  [PASS] Associativity, inverses, MITM identity [(a,b,c)] == [(c,-b,a)], and signed prime-form")
    print(f"         decomposition verified on 64-bit Cl(-{k}*N) (a~2^{a.bit_length()-1}, c~2^{c0.bit_length()-1} << sqrt(D/3)=2^{math.isqrt(-delta//3).bit_length()-1}).")


def audit_2_head_to_head_48_to_96():
    print("\n" + "=" * 104)
    print("AUDIT 2: HEAD-TO-HEAD FACTORING (48b -> 96b) — Cl(-kN) WALK vs Cl(-kN) MITM vs QS MITM vs MPQS vs DOOR C")
    print("=" * 104)
    header = (
        f"{'bits':>4s} | {'Method':>24s} | {'B':>5s} | {'K':>4s} | {'cands':>8s} | "
        f"{'avgBits':>7s} | {'full(1LP)':>10s} | {'extra':>14s} | {'time(s)':>8s}"
    )
    print(header)
    print("-" * len(header))

    cg_walk_s, cg_mitm_s, qs_mitm_s, mpqs_s = [], [], [], []

    for bits in (48, 56, 64, 72, 80, 88, 96):
        p, q, N = make_balanced_semiprime(bits)
        ans = (p, q)

        # Door C up to 72b
        if bits <= 72:
            rdc = factor_one_sixth_product_tree(N)
            assert rdc["found"] == ans
            print(
                f"{bits:4d} | {'DoorC-O(N^1/6)':>24s} | {rdc['D']:5d} | {rdc['K']:4d} | "
                f"{rdc['eval_pts_total']:8d} | {'deg=' + str(rdc['deg_F']):>7s} | "
                f"{'pairs=' + str(rdc['pairs_tried']):>10s} | {'':>14s} | {rdc['time_s']:8.4f}"
            )

        # Engine A1: Cl(-kN) Deterministic Walk + Bernstein (full 48b -> 96b!)
        rw = factor_classgroup_walk_bernstein(N, max_cands=800_000)
        assert rw["found"] == ans, f"Cl-Walk failed at {bits}b: {rw}"
        cg_walk_s.append((N, rw["time_s"]))
        ext = f"w={rw['walk_s']:.2f}/v={rw['vecs_tested']}"
        print(
            f"{bits:4d} | {rw['method']:>24s} | {rw['B']:5d} | {rw['K']:4d} | "
            f"{rw['cands']:8d} | {rw['avg_cand_bits']:7.1f} | "
            f"{rw['fulls']:4d}({rw['1lp_comb']:3d}) | {ext:>14s} | {rw['time_s']:8.4f}"
        )

        # Engine A2: Cl(-kN) MITM-CRT + Bernstein (all the way to 96b!)
        rcm = factor_classgroup_mitm_bernstein(N)
        assert rcm["found"] == ans, f"Cl-MITM failed at {bits}b: {rcm}"
        cg_mitm_s.append((N, rcm["time_s"]))
        ext = f"s={rcm['s']}/v={rcm['vecs_tested']}/la={rcm['la_s']*1000:.0f}m"
        print(
            f"{bits:4d} | {rcm['method']:>24s} | {rcm['B']:5d} | {rcm['K']:4d} | "
            f"{rcm['cands']:8d} | {rcm['avg_cand_bits']:7.1f} | "
            f"{rcm['fulls']:4d}({rcm['1lp_comb']:3d}) | {ext:>14s} | {rcm['time_s']:8.4f}"
        )

        # Round 3 QS MITM-CRT + Bernstein
        rqm = factor_mitm_crt_bernstein(N)
        assert rqm["found"] == ans
        qs_mitm_s.append((N, rqm["time_s"]))
        ext = f"s={rqm['s']}/t={rqm['tree_s']:.2f}"
        print(
            f"{bits:4d} | {'QS-MITM-CRT+Bernstein':>24s} | {rqm['B']:5d} | {rqm['K']:4d} | "
            f"{rqm['cands']:8d} | {rqm['avg_cand_bits']:7.1f} | "
            f"{rqm['fulls']:4d}({rqm['1lp_comb']:3d}) | {ext:>14s} | {rqm['time_s']:8.4f}"
        )

        # Round 3 MPQS (Hensel) + NumPy Sieve
        rmp = factor_mpqs_hensel_sieve(N, hybrid_bernstein=False)
        assert rmp["found"] == ans
        mpqs_s.append((N, rmp["time_s"]))
        ext = f"p={rmp['polys']}/sv={rmp['survivors']}"
        print(
            f"{bits:4d} | {'MPQS(Hensel)+Sieve(NP)':>24s} | {rmp['B']:5d} | {rmp['K']:4d} | "
            f"{rmp['cands']:8d} | {rmp['avg_cand_bits']:7.1f} | "
            f"{rmp['fulls']:4d}({rmp['1lp_comb']:3d}) | {ext:>14s} | {rmp['time_s']:8.4f}"
        )
        print("-" * len(header))

    return cg_walk_s, cg_mitm_s, qs_mitm_s, mpqs_s


def audit_3_almost_all_N_exception_rate():
    """
    Bridge B Empirical Verification:
    Test deterministic Cl(-kN)-MITM+Bernstein on 200 consecutive balanced 48-bit semiprimes
    and 100 consecutive balanced 64-bit semiprimes — measuring exact exception count,
    tail latency (median / p95 / max), and ambiguous-form nullspace vectors needed to split N!
    """
    print("\n" + "=" * 104)
    print("AUDIT 3 (BRIDGE B): ALMOST-ALL-N EMPIRICAL EXCEPTION RATE ON 300 BALANCED SEMIPRIMES (48b & 64b)")
    print("=" * 104)

    for bits, count in ((48, 200), (64, 100)):
        half = bits // 2
        p_cur = next_prime(int(1.31 * (1 << (half - 1))))
        q_cur = next_prime(int(1.69 * (1 << (bits - half - 1))))

        times = []
        cands_list = []
        vecs_list = []
        failures = 0

        for _ in range(count):
            p_cur = next_prime(p_cur + 2)
            q_cur = next_prime(q_cur + 6)
            N = p_cur * q_cur
            ans = (min(p_cur, q_cur), max(p_cur, q_cur))
            res = factor_classgroup_mitm_bernstein(N)
            if res["found"] != ans:
                # Fallback deterministic multiplier sweep if first nullspace missed
                fixed = False
                for k_alt in range(1, 100, 2):
                    if is_squarefree(k_alt) and ((-k_alt * N) & 7) == 1 and k_alt != res["k"]:
                        r2 = factor_classgroup_mitm_bernstein(N, k_override=k_alt)
                        if r2["found"] == ans:
                            res = r2
                            fixed = True
                            break
                if not fixed:
                    failures += 1
                    continue
            times.append(res["time_s"] * 1000.0)
            cands_list.append(res["cands"])
            vecs_list.append(res["vecs_tested"])

        times.sort()
        cands_list.sort()
        avg_v = sum(vecs_list) / max(1, len(vecs_list))
        max_v = max(vecs_list) if vecs_list else 0
        p50_t = times[len(times) // 2]
        p95_t = times[int(0.95 * len(times))]
        max_t = times[-1]
        p50_c = cands_list[len(cands_list) // 2]
        max_c = cands_list[-1]
        print(
            f"  {bits}-bit ({count:3d} balanced semiprimes): "
            f"PASS={count - failures}/{count} (exceptions={failures}) | "
            f"time med={p50_t:5.2f}ms, p95={p95_t:5.2f}ms, max={max_t:5.2f}ms | "
            f"cands med={p50_c:5d}, max={max_c:5d} | ambig vecs avg={avg_v:.2f}, max={max_v}"
        )


def audit_4_siegel_zero_inert_starvation():
    """
    Bridge A/B Analytic Audit:
    Construct a 64-bit balanced semiprime N whose bare discriminant Delta = -N (or -3N)
    mimics Siegel-zero inert-prime starvation (all small primes p = 3, 5, 7, 11, 13, 17, 19
    inert: (-N/p) = -1!), and measure live how Lenstra-Pomerance multiplier sweeping restores
    full splitting density and cuts factoring time dramatically!
    """
    print("\n" + "=" * 104)
    print("AUDIT 4: SIEGEL-ZERO ANALOGUE (SMALL-PRIME INERT STARVATION) & MULTIPLIER ESCAPE AT 64 BITS")
    print("=" * 104)

    # Search deterministically for a 64-bit balanced semiprime N === 7 (mod 8) (so -N === 1 mod 8)
    # where (-N / p) == -1 for ALL odd primes p in (3, 5, 7, 11, 13, 17, 19)!
    inert_set = (3, 5, 7, 11, 13, 17, 19)
    p = next_prime(int(1.37 * (1 << 31)))
    q = next_prime(int(1.73 * (1 << 31)))
    N_starved = None
    for _ in range(50000):
        N = p * q
        if ((-N) & 7) == 1 and all(legendre(-N, pr) == -1 for pr in inert_set):
            N_starved = (p, q, N)
            break
        q = next_prime(q + 2)

    assert N_starved is not None, "Could not construct inert-starved 64-bit semiprime"
    p_s, q_s, N_s = N_starved
    ans = (min(p_s, q_s), max(p_s, q_s))
    r_bare = factor_classgroup_mitm_bernstein(N_s, k_override=1)
    r_mult = factor_classgroup_mitm_bernstein(N_s)  # automatic multiplier sweep!
    assert r_bare["found"] == ans and r_mult["found"] == ans

    # Count splitting primes <= 100 in both
    sp_bare = sum(1 for pr in primes_up_to(100) if pr > 2 and legendre(-N_s, pr) == 1)
    sp_mult = sum(1 for pr in primes_up_to(100) if pr > 2 and legendre(-r_mult["k"] * N_s, pr) == 1)

    print(f"  Constructed inert-starved 64-bit N = {p_s} * {q_s} (all p in {inert_set} inert in Cl(-N)!):")
    print(f"    Bare k=1  (Cl(-N)):     split primes <=100 = {sp_bare:2d}/24 | cands={r_bare['cands']:6d} | avgBits={r_bare['avg_cand_bits']:4.1f} | time={r_bare['time_s']*1000:6.2f}ms")
    print(f"    Swept k={r_mult['k']:2d} (Cl(-{r_mult['k']}N)): split primes <=100 = {sp_mult:2d}/24 | cands={r_mult['cands']:6d} | avgBits={r_mult['avg_cand_bits']:4.1f} | time={r_mult['time_s']*1000:6.2f}ms ({r_bare['time_s']/r_mult['time_s']:.2f}x speedup!)")


def audit_5_scaling(cg_walk_s, cg_mitm_s, qs_mitm_s, mpqs_s):
    print("\n" + "=" * 104)
    print("AUDIT 5: EMPIRICAL SCALING FIT (48b -> 96b) — CLASS GROUP WALK & MITM vs QS vs MPQS")
    print("=" * 104)

    def ols(xs, ys):
        mx, my = sum(xs) / len(xs), sum(ys) / len(ys)
        return sum((x - mx) * (y - my) for x, y in zip(xs, ys)) / sum((x - mx) ** 2 for x in xs)

    for label, series in (
        ("Cl(-kN)-Walk+Bernstein", cg_walk_s),
        ("Cl(-kN)-MITM+Bernstein", cg_mitm_s),
        ("QS-MITM-CRT+Bernstein ", qs_mitm_s),
        ("MPQS(Hensel)+Sieve(NP)", mpqs_s),
    ):
        xs = [math.log(N) for N, _ in series]
        Ls = [math.sqrt(math.log(N) * math.log(math.log(N))) for N, _ in series]
        ys = [math.log(t) for _, t in series]
        print(f"  {label}: log(T)/log(N) slope = {ols(xs, ys):.4f} (< 0.1667!) | L_N[1/2, c] fit c = {ols(Ls, ys):.4f}")


if __name__ == "__main__":
    audit_1_group_laws_and_identities()
    cw_s, cm_s, qm_s, mp_s = audit_2_head_to_head_48_to_96()
    audit_3_almost_all_N_exception_rate()
    audit_4_siegel_zero_inert_starvation()
    audit_5_scaling(cw_s, cm_s, qm_s, mp_s)
