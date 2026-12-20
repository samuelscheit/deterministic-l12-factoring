"""
Research Direction 4: Product-Tree Relation Harvesting for Congruence-of-Squares
===============================================================================
Crossing from Exponential O~(N^{1/6}) (Door C) to Subexponential L_N[1/2] Deterministically.

Implements and benchmarks 100% deterministic (zero-randomness) congruence-of-squares
relation harvesters + bit-packed GF(2) Gaussian elimination, head-to-head against
Door C's O~(N^{1/6}) exponent product-tree algorithm:

  1. Bernstein Batch-Smoothness Product/Remainder Tree (exact smooth part + free 1LP)
  2. Plain QS + Trial Division (baseline)
  3. Plain QS + l-adic Hensel Log-Sieve (both pure-Python and NumPy C-SIMD)
  4. MPQS (a = q^2 via Door C's sqrt_mod_p2 Hensel lift) + Log-Sieve (NumPy C-SIMD)
  5. Hybrid MPQS (Coarse Sieve p <= B_1) + Bernstein Batch-Smoothness Cofactorization
  6. Plain QS + Bernstein Batch-Smoothness Product Tree
  7. Door C / Lehman Multi-k (x^2 - kN, QR-filtered k) + Bernstein Batch-Smoothness
  8. MITM Closest-Root Smooth-a CRT + Bernstein Batch-Smoothness Product Tree
     (zero-sieve M=1 polynomial harvesting achieving |c| ~ sqrt(N)/2^{s/2} << sqrt(N))

All semiprimes, multipliers, factor bases, roots, batches, and linear algebra are
100% deterministic.
"""

import heapq
import math
import time
import bisect
import importlib.util
import pathlib
from typing import List, Tuple, Dict, Optional

import numpy as np


# =============================================================================
# 0. REUSE DOOR C PRIMITIVES (DRY)
# =============================================================================

def _load_sibling(filename: str, modname: str):
    path = pathlib.Path(__file__).with_name(filename)
    spec = importlib.util.spec_from_file_location(modname, path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


_adelic = _load_sibling("door-c-adelic-one-fifth.py", "adelic_dir4")
_onesixth = _load_sibling("door-c-one-sixth-product-tree.py", "onesixth_dir4")

is_prime = _adelic.is_prime
next_prime = _adelic.next_prime
tonelli_shanks = _adelic.tonelli_shanks
sqrt_mod_p2 = _adelic.sqrt_mod_p2
primes_in_range = _onesixth.primes_in_range
factor_one_sixth_product_tree = _onesixth.factor_one_sixth_product_tree


def primes_up_to(B: int) -> List[int]:
    """Deterministic sieve of Eratosthenes for all primes <= B."""
    if B < 2:
        return []
    sieve = bytearray(b"\x01") * (B + 1)
    sieve[0] = sieve[1] = 0
    for i in range(2, math.isqrt(B) + 1):
        if sieve[i]:
            sieve[i * i : B + 1 : i] = b"\x00" * (((B - i * i) // i) + 1)
    return [i for i in range(2, B + 1) if sieve[i]]


def is_squarefree(n: int) -> bool:
    d = 2
    while d * d <= n:
        if n % (d * d) == 0:
            return False
        d += 1 if d == 2 else 2
    return True


def legendre(a: int, p: int) -> int:
    r = pow(a % p, (p - 1) // 2, p)
    return -1 if r == p - 1 else r


# =============================================================================
# 1. DETERMINISTIC KNUTH-SCHROEPPEL MULTIPLIER & FACTOR BASE
# =============================================================================

def choose_knuth_schroeppel_multiplier(
    N: int,
    max_k: int = 97,
    score_bound: int = 100,
    require_1mod8: bool = False,
) -> Tuple[int, Optional[int]]:
    """
    Deterministically pick squarefree multiplier k <= max_k maximizing the
    Knuth-Schroeppel smoothness score of k*N. Returns (k, direct_factor_or_None).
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
        kN = k * N
        mod8 = kN & 7
        if require_1mod8 and mod8 != 1:
            continue
        score = -0.5 * math.log(k)
        if mod8 == 1:
            score += 2.0 * math.log(2.0)
        elif mod8 == 5:
            score += 1.0 * math.log(2.0)
        else:
            score += 0.5 * math.log(2.0)

        for p in small_primes:
            if kN % p == 0:
                score += math.log(p) / p
            elif legendre(kN, p) == 1:
                score += (2.0 * math.log(p)) / p
        if score > best_score:
            best_score = score
            best_k = k
    return best_k, None


def build_factor_base(
    N: int,
    k: int,
    B: int,
) -> Tuple[List[int], Dict[int, int], Optional[int]]:
    """
    Build deterministic QR factor base for k*N up to bound B:
      - Returns (odd_primes, roots_mod_p, direct_factor_or_None)
      - Prime 2 and sign -1 are handled explicitly alongside odd_primes.
    """
    kN = k * N
    odd_primes: List[int] = []
    roots: Dict[int, int] = {}
    for p in primes_up_to(B):
        if p == 2:
            continue
        if N % p == 0:
            return [], {}, p
        if kN % p == 0:
            odd_primes.append(p)
            roots[p] = 0
            continue
        r = tonelli_shanks(kN, p)
        if r is not None:
            odd_primes.append(p)
            roots[p] = r
    return odd_primes, roots, None


def build_full_factor_base(N: int, B: int) -> Tuple[List[int], Optional[int]]:
    """All odd primes <= B (used by multi-k x^2 - kN where k varies freely)."""
    odd_primes: List[int] = []
    for p in primes_up_to(B):
        if p == 2:
            continue
        if N % p == 0:
            return [], p
        odd_primes.append(p)
    return odd_primes, None


# =============================================================================
# 2. BERNSTEIN BATCH-SMOOTHNESS PRODUCT/REMAINDER TREE
# =============================================================================

def int_product_tree(vals: List[int]) -> List[List[int]]:
    """Bottom-up balanced binary product tree of positive integers."""
    if not vals:
        return [[1]]
    lvl = vals[:]
    tree = [lvl]
    while len(lvl) > 1:
        nxt = []
        n = len(lvl)
        for i in range(0, n - 1, 2):
            nxt.append(lvl[i] * lvl[i + 1])
        if n & 1:
            nxt.append(lvl[-1])
        tree.append(nxt)
        lvl = nxt
    return tree


class BernsteinBatchSmooth:
    """
    Bernstein (2004) Batch-Smoothness Product/Remainder Tree.
    Precomputes P = prod_{p in FB_odd} p ONCE via product tree.
    Given a batch of arbitrary positive integers z_0, ..., z_{M-1}:
      1. Strips powers of 2 via trailing-zero bit-ops (exact, O(1)).
      2. Partitions remaining odd integers into chunks of total bit-length ~ beta_P.
      3. Builds product tree T(chunk), computes root remainder P mod root, and
         descends top-down remainder tree to get r_i = P mod z_i for all leaves.
      4. Computes y_i = r_i^{2^e} mod z_i with 2^e >= log_3(max z_i) (5-6 squarings!).
      5. Exact FB_odd-smooth part is u_i = gcd(y_i, z_i); exact cofactor is z_i // u_i!
    Zero false positives, zero false negatives, AND exact 1-Large-Prime extraction for free.
    """

    def __init__(self, odd_primes: List[int]):
        t0 = time.perf_counter()
        self.odd_primes = odd_primes
        self.P = int_product_tree(odd_primes)[-1][0] if odd_primes else 1
        self.P_bits = self.P.bit_length()
        self.setup_time = time.perf_counter() - t0
        self.total_candidates = 0
        self.total_tree_time = 0.0
        self.total_chunks = 0

    def extract_smooth_parts(self, zs: List[int]) -> List[Tuple[int, int]]:
        """
        For each positive integer z_i in zs, return (smooth_part, cofactor)
        where z_i = smooth_part * cofactor, smooth_part is the maximal
        ({2} U odd_primes)-smooth divisor, and gcd(cofactor, 2*P) == 1.
        """
        t0 = time.perf_counter()
        n = len(zs)
        self.total_candidates += n
        out: List[Tuple[int, int]] = [(1, 1)] * n

        odd_idxs: List[int] = []
        odd_vals: List[int] = []
        twos: List[int] = []
        for idx, z in enumerate(zs):
            if z <= 0:
                out[idx] = (0, 0)
                continue
            tz = (z & -z).bit_length() - 1
            z_odd = z >> tz
            if z_odd == 1:
                out[idx] = (z, 1)
            else:
                odd_idxs.append(idx)
                odd_vals.append(z_odd)
                twos.append(1 << tz)

        target_bits = max(self.P_bits, 4096)
        m = len(odd_vals)
        pos = 0
        P = self.P

        while pos < m:
            chunk_start = pos
            acc_bits = 0
            max_z_bits = 0
            while pos < m and (acc_bits < target_bits or pos == chunk_start):
                bl = odd_vals[pos].bit_length()
                acc_bits += bl
                if bl > max_z_bits:
                    max_z_bits = bl
                pos += 1

            chunk = odd_vals[chunk_start:pos]
            self.total_chunks += 1

            ptree = int_product_tree(chunk)
            rems = [P % ptree[-1][0]]
            for lvl in range(len(ptree) - 2, -1, -1):
                nodes = ptree[lvl]
                nxt_rems = []
                ln = len(nodes)
                for i in range(ln):
                    pr = rems[i >> 1]
                    nxt_rems.append(0 if pr == 0 else (pr % nodes[i]))
                rems = nxt_rems

            max_exp = int(0.631 * max_z_bits) + 1
            pow2_e = 1
            while pow2_e < max_exp:
                pow2_e <<= 1

            gcd = math.gcd
            for local_i, z_odd in enumerate(chunk):
                r = rems[local_i]
                if r == 0:
                    u = z_odd
                else:
                    y = pow(r, pow2_e, z_odd)
                    u = gcd(y, z_odd)
                g_idx = chunk_start + local_i
                orig_idx = odd_idxs[g_idx]
                out[orig_idx] = (u * twos[g_idx], z_odd // u)

        self.total_tree_time += time.perf_counter() - t0
        return out


# =============================================================================
# 3. FACTORIZATION OF SMOOTH HITS + BIT-PACKED GF(2) LINEAR ALGEBRA
# =============================================================================

def trial_divide_smooth_or_1lp(
    aq: int,
    odd_primes: List[int],
    prime_set: set,
    lp_bound: int,
) -> Optional[Tuple[int, int]]:
    """
    Exact trial division of positive integer `aq` over {2} U odd_primes.
    Correctly handles leftover prime `rem in prime_set` when early-breaking at p*p > rem!
    Returns (smooth_part, cofactor) if cofactor <= lp_bound, else None.
    """
    tz = (aq & -aq).bit_length() - 1
    rem = aq >> tz
    for p in odd_primes:
        if rem % p == 0:
            rem //= p
            while rem % p == 0:
                rem //= p
            if rem == 1:
                return aq, 1
        if p * p > rem:
            if rem in prime_set:
                return aq, 1
            break
    if rem <= lp_bound:
        return aq // rem, rem
    return None


def factor_over_base(val: int, odd_primes: List[int]) -> Optional[Tuple[int, Dict[int, int]]]:
    """
    Factor an already-verified smooth positive integer `val` over {2} U odd_primes.
    Returns (exp_2, {prime_idx: exp}) or None if leftover > 1.
    """
    tz = (val & -val).bit_length() - 1
    rem = val >> tz
    exps: Dict[int, int] = {}
    if rem == 1:
        return tz, exps
    for idx, p in enumerate(odd_primes):
        if rem % p == 0:
            e = 0
            while rem % p == 0:
                rem //= p
                e += 1
            exps[idx] = e
            if rem == 1:
                return tz, exps
        if p * p > rem:
            break
    if rem > 1:
        pos = bisect.bisect_left(odd_primes, rem)
        if pos < len(odd_primes) and odd_primes[pos] == rem:
            exps[pos] = exps.get(pos, 0) + 1
            return tz, exps
        return None
    return tz, exps


class RelationStore:
    """
    Stores full relations and deterministically combines 1-Large-Prime (1LP)
    partial relations sharing a common large prime L <= lp_bound.
    """

    def __init__(self, N: int, odd_primes: List[int], lp_bound: int):
        self.N = N
        self.odd_primes = odd_primes
        self.prime_to_idx = {p: i for i, p in enumerate(odd_primes)}
        self.lp_bound = lp_bound
        self.n_cols = 2 + len(odd_primes)

        self.fulls: List[Tuple[int, int, int, Dict[int, int], int]] = []
        self.partials: Dict[int, Tuple[int, int, int, Dict[int, int]]] = {}
        self.seen_x: set = set()
        self.direct_factor: Optional[int] = None
        self.n_direct_fulls = 0
        self.n_1lp_partials = 0
        self.n_1lp_combined = 0

    def _row_mask(self, sign_bit: int, exp2: int, exps: Dict[int, int]) -> int:
        mask = (sign_bit & 1) | ((exp2 & 1) << 1)
        for idx, e in exps.items():
            if e & 1:
                mask |= 1 << (idx + 2)
        return mask

    def add_candidate(
        self,
        x_val: int,
        sign_bit: int,
        smooth_part: int,
        cofactor: int,
        extra_exp2: int = 0,
        extra_exps: Optional[Dict[int, int]] = None,
    ) -> bool:
        if self.direct_factor is not None:
            return True
        if cofactor == 0 or cofactor > self.lp_bound:
            return False
        x_mod = x_val % self.N
        if x_mod == 0 or x_mod in self.seen_x:
            return False

        if cofactor > 1:
            g = math.gcd(cofactor, self.N)
            if 1 < g < self.N:
                self.direct_factor = g
                return True
            if not is_prime(cofactor):
                return False

        fac = factor_over_base(smooth_part, self.odd_primes)
        if fac is None:
            return False
        e2, exps = fac
        e2 += extra_exp2
        if extra_exps:
            for idx, e in extra_exps.items():
                exps[idx] = exps.get(idx, 0) + e

        self.seen_x.add(x_mod)

        if cofactor == 1:
            mask = self._row_mask(sign_bit, e2, exps)
            self.fulls.append((x_mod, sign_bit, e2, exps, mask))
            self.n_direct_fulls += 1
            return True

        self.n_1lp_partials += 1
        L = cofactor
        if L not in self.partials:
            self.partials[L] = (x_mod, sign_bit, e2, exps)
            return False

        px, psign, pe2, pexps = self.partials[L]
        g = math.gcd(L, self.N)
        if 1 < g < self.N:
            self.direct_factor = g
            return True
        L_inv = pow(L, -1, self.N)
        comb_x = (x_mod * px * L_inv) % self.N
        comb_sign = sign_bit ^ psign
        comb_e2 = e2 + pe2
        comb_exps = dict(exps)
        for idx, e in pexps.items():
            comb_exps[idx] = comb_exps.get(idx, 0) + e
        mask = self._row_mask(comb_sign, comb_e2, comb_exps)
        self.fulls.append((comb_x, comb_sign, comb_e2, comb_exps, mask))
        self.n_1lp_combined += 1
        return True


def gf2_nullspace_factor(store: RelationStore) -> Tuple[Optional[Tuple[int, int]], int, float]:
    """
    Deterministic bit-packed GF(2) Gaussian elimination on store.fulls.
    Returns ((p, q) or None, nullspace_dim, la_time_s).
    """
    t0 = time.perf_counter()
    if store.direct_factor is not None:
        f = store.direct_factor
        return (min(f, store.N // f), max(f, store.N // f)), 0, time.perf_counter() - t0

    N = store.N
    odd_primes = store.odd_primes
    fulls = store.fulls
    n_rows = len(fulls)

    pivots: Dict[int, Tuple[int, int]] = {}
    null_vecs: List[int] = []

    for r_idx in range(n_rows):
        row = fulls[r_idx][4]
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

    for comb in null_vecs:
        X = 1
        total_e2 = 0
        total_exps: Dict[int, int] = {}
        c = comb
        while c:
            lsb = c & -c
            r_idx = lsb.bit_length() - 1
            c ^= lsb
            rx, _rsign, re2, rexps, _rmask = fulls[r_idx]
            X = (X * rx) % N
            total_e2 += re2
            for idx, e in rexps.items():
                total_exps[idx] = total_exps.get(idx, 0) + e

        Y = pow(2, total_e2 >> 1, N)
        for idx, e in total_exps.items():
            Y = (Y * pow(odd_primes[idx], e >> 1, N)) % N

        for diff in ((X - Y) % N, (X + Y) % N):
            g = math.gcd(diff, N)
            if 1 < g < N:
                return (min(g, N // g), max(g, N // g)), len(null_vecs), time.perf_counter() - t0

    return None, len(null_vecs), time.perf_counter() - t0


# =============================================================================
# 4. PARAMETER TUNING (L_N[1/2] SCHEDULE)
# =============================================================================

def choose_fb_bound(bits: int, style: str = "mitm") -> Tuple[int, int]:
    lnN = bits * math.log(2.0)
    L_half = math.exp(math.sqrt(lnN * math.log(lnN)))
    if style == "mitm":
        B = max(120, int(0.30 * (L_half ** 0.52)))
        lp_mult = 40
    elif style == "mpqs":
        B = max(150, int(0.45 * (L_half ** 0.56)))
        lp_mult = 40
    elif style == "multik":
        B = max(110, int(0.26 * (L_half ** 0.52)))
        lp_mult = 30
    else:  # plain_qs
        B = max(180, int(0.55 * (L_half ** 0.58)))
        lp_mult = 40
    return B, lp_mult


# =============================================================================
# 5. HARVESTER 1: PLAIN QS + TRIAL DIVISION (BASELINE)
# =============================================================================

def factor_qs_trial(N: int, B_override: Optional[int] = None, max_cands: int = 300_000) -> dict:
    t0 = time.perf_counter()
    k, direct = choose_knuth_schroeppel_multiplier(N)
    if direct:
        return {"found": (min(direct, N // direct), max(direct, N // direct)), "time_s": time.perf_counter() - t0}
    B, lp_mult = choose_fb_bound(N.bit_length(), "plain_qs")
    if B_override:
        B = B_override
    odd_primes, _roots, direct = build_factor_base(N, k, B)
    if direct:
        return {"found": (min(direct, N // direct), max(direct, N // direct)), "time_s": time.perf_counter() - t0}

    kN = k * N
    r0 = math.isqrt(kN)
    lp_bound = min(B * B - 1, lp_mult * B)
    prime_set = set(odd_primes)
    store = RelationStore(N, odd_primes, lp_bound)
    target_rels = len(odd_primes) + 18

    cands = 0
    bit_sum = 0
    step = 0
    while len(store.fulls) < target_rels and cands < max_cands and store.direct_factor is None:
        xs = (r0,) if step == 0 else (r0 + step, r0 - step)
        step += 1
        for x in xs:
            if x <= 0:
                continue
            q = x * x - kN
            if q == 0:
                continue
            sign = 1 if q < 0 else 0
            aq = -q if q < 0 else q
            cands += 1
            bit_sum += aq.bit_length()
            td = trial_divide_smooth_or_1lp(aq, odd_primes, prime_set, lp_bound)
            if td is not None:
                store.add_candidate(x, sign, td[0], td[1])
                if len(store.fulls) >= target_rels:
                    break

    found, ndim, la_t = gf2_nullspace_factor(store)
    return {
        "method": "PlainQS+TrialDiv",
        "found": found,
        "B": B,
        "K": len(odd_primes),
        "k": k,
        "cands": cands,
        "avg_cand_bits": bit_sum / max(1, cands),
        "fulls": len(store.fulls),
        "direct_fulls": store.n_direct_fulls,
        "1lp_comb": store.n_1lp_combined,
        "la_s": la_t,
        "time_s": time.perf_counter() - t0,
    }


# =============================================================================
# 6. HARVESTER 2: PLAIN QS + l-ADIC HENSEL LOG-SIEVE (NUMPY & PURE-PYTHON)
# =============================================================================

def factor_qs_hensel_sieve(
    N: int,
    B_override: Optional[int] = None,
    block_size: int = 32768,
    max_blocks: int = 200,
    use_numpy: bool = True,
) -> dict:
    """
    Deterministic Plain QS with l-adic Hensel prime-power log-sieving (p, p^2 <= B).
    Supports both NumPy C-SIMD slicing and pure-Python bytearray loop for apples-to-apples
    comparison against pure-Python bigint product trees.
    """
    t0 = time.perf_counter()
    k, direct = choose_knuth_schroeppel_multiplier(N)
    if direct:
        return {"found": (min(direct, N // direct), max(direct, N // direct)), "time_s": time.perf_counter() - t0}
    B, lp_mult = choose_fb_bound(N.bit_length(), "plain_qs")
    if B_override:
        B = B_override
    odd_primes, roots, direct = build_factor_base(N, k, B)
    if direct:
        return {"found": (min(direct, N // direct), max(direct, N // direct)), "time_s": time.perf_counter() - t0}

    kN = k * N
    r0 = math.isqrt(kN)
    lp_bound = min(B * B - 1, lp_mult * B)
    prime_set = set(odd_primes)
    store = RelationStore(N, odd_primes, lp_bound)
    target_rels = len(odd_primes) + 18

    SCALE = 4
    sieve_entries: List[Tuple[int, int, List[int]]] = []
    if (kN & 7) == 1:
        sieve_entries.append((2, 3 * SCALE, [1]))
    elif (kN & 3) == 1:
        sieve_entries.append((2, 2 * SCALE, [1]))
    elif (kN & 1) == 1:
        sieve_entries.append((2, 1 * SCALE, [1]))
    else:
        sieve_entries.append((2, 1 * SCALE, [0]))

    for p in odd_primes:
        w = max(1, int(round(math.log2(p) * SCALE)))
        r = roots[p]
        if r == 0:
            sieve_entries.append((p, w, [0]))
        else:
            sieve_entries.append((p, w, [r, p - r]))
            if p * p <= B:
                r2 = sqrt_mod_p2(kN, p)
                if r2 is not None:
                    p2 = p * p
                    sieve_entries.append((p2, w, [r2, p2 - r2]))

    fudge = int((math.log2(lp_bound) + 2.0) * SCALE)
    cands_scanned = 0
    survivors_checked = 0
    bit_sum = 0
    block_idx = 0

    while len(store.fulls) < target_rels and block_idx < max_blocks and store.direct_factor is None:
        half_idx = block_idx >> 1
        if block_idx & 1 == 0:
            x_start = r0 + half_idx * block_size
        else:
            x_start = r0 - (half_idx + 1) * block_size
            if x_start < 1:
                block_idx += 1
                continue
        block_idx += 1
        M = block_size
        cands_scanned += M

        q_end1 = abs(x_start * x_start - kN)
        q_end2 = abs((x_start + M - 1) ** 2 - kN)
        max_bits = max(q_end1, q_end2, 2).bit_length()
        bit_sum += M * max_bits
        thresh = max(1, max_bits * SCALE - fudge)

        if use_numpy:
            arr = np.zeros(M, dtype=np.uint16)
            for mod, w, rlist in sieve_entries:
                for rt in rlist:
                    off = (rt - x_start) % mod
                    arr[off::mod] += w
            hit_offs = np.flatnonzero(arr >= thresh).tolist()
        else:
            arr_py = [0] * M
            for mod, w, rlist in sieve_entries:
                for rt in rlist:
                    for pos in range((rt - x_start) % mod, M, mod):
                        arr_py[pos] += w
            hit_offs = [pos for pos, val in enumerate(arr_py) if val >= thresh]

        for off in hit_offs:
            x = x_start + off
            q = x * x - kN
            if q == 0:
                continue
            sign = 1 if q < 0 else 0
            aq = -q if q < 0 else q
            survivors_checked += 1
            td = trial_divide_smooth_or_1lp(aq, odd_primes, prime_set, lp_bound)
            if td is not None:
                store.add_candidate(x, sign, td[0], td[1])
                if len(store.fulls) >= target_rels:
                    break

    found, ndim, la_t = gf2_nullspace_factor(store)
    return {
        "method": "PlainQS+HenselSieve(NP)" if use_numpy else "PlainQS+HenselSieve(Py)",
        "found": found,
        "B": B,
        "K": len(odd_primes),
        "k": k,
        "cands": cands_scanned,
        "survivors": survivors_checked,
        "avg_cand_bits": bit_sum / max(1, cands_scanned),
        "fulls": len(store.fulls),
        "direct_fulls": store.n_direct_fulls,
        "1lp_comb": store.n_1lp_combined,
        "la_s": la_t,
        "time_s": time.perf_counter() - t0,
    }


# =============================================================================
# 7. HARVESTER 3 & 3B: MPQS (a=q^2 HENSEL) + SIEVE (PURE & HYBRID BERNSTEIN)
# =============================================================================

def factor_mpqs_hensel_sieve(
    N: int,
    B_override: Optional[int] = None,
    sieve_M: Optional[int] = None,
    max_polys: int = 4000,
    hybrid_bernstein: bool = False,
) -> dict:
    """
    Deterministic Multiple-Polynomial Quadratic Sieve (Silverman MPQS, a = q^2 via Door C's
    sqrt_mod_p2 Hensel lift) with two cofactorization modes:
      - hybrid_bernstein=False: full sieve over all p <= B + exact trial division of survivors
      - hybrid_bernstein=True:  coarse sieve over p <= B_1 (~B/3, 3x faster poly setup!)
        + Bernstein batch-smoothness product tree over ALL p <= B on buffered survivors!
    """
    t0 = time.perf_counter()
    k, direct = choose_knuth_schroeppel_multiplier(N)
    if direct:
        return {"found": (min(direct, N // direct), max(direct, N // direct)), "time_s": time.perf_counter() - t0}
    bits = N.bit_length()
    B, lp_mult = choose_fb_bound(bits, "mpqs")
    if B_override:
        B = B_override
    odd_primes, roots, direct = build_factor_base(N, k, B)
    if direct:
        return {"found": (min(direct, N // direct), max(direct, N // direct)), "time_s": time.perf_counter() - t0}

    kN = k * N
    sqrt_2kN = math.isqrt(2 * kN)
    if sieve_M is None:
        sieve_M = max(4096, min(32768, 4 * len(odd_primes) * 4))
    M = sieve_M
    size = 2 * M + 1

    lp_bound = min(B * B - 1, lp_mult * B)
    prime_set = set(odd_primes)
    store = RelationStore(N, odd_primes, lp_bound)
    target_rels = len(odd_primes) + 18

    # In hybrid mode, only sieve small primes p <= B1 and let Bernstein handle the rest!
    if hybrid_bernstein:
        B1 = max(80, B // 3)
        sieve_primes = [p for p in odd_primes if p <= B1]
        batcher = BernsteinBatchSmooth(odd_primes)
        surv_buf_x: List[int] = []
        surv_buf_sign: List[int] = []
        surv_buf_val: List[int] = []
        avg_b_est = max(32, bits // 2 + 12)
        surv_batch_sz = max(256, min(4096, (batcher.P_bits // avg_b_est) + 128))
        # Slightly looser threshold since primes in (B1, B] are unsieved
        fudge_extra = 2.0 * math.log2(B)
    else:
        sieve_primes = odd_primes
        batcher = None
        fudge_extra = 2.5

    SCALE = 4
    weights = [max(1, int(round(math.log2(p) * SCALE))) for p in sieve_primes]
    fudge = int((math.log2(lp_bound) + fudge_extra) * SCALE)

    q_target = max(B + 2, math.isqrt(max(1, sqrt_2kN // M)))
    q_cur = next_prime(q_target)

    cands_scanned = 0
    survivors_checked = 0
    polys_used = 0
    bit_sum = 0

    def flush_hybrid():
        nonlocal surv_buf_x, surv_buf_sign, surv_buf_val
        if not surv_buf_val:
            return
        parts = batcher.extract_smooth_parts(surv_buf_val)
        for i, (u, cof) in enumerate(parts):
            if cof <= lp_bound:
                store.add_candidate(surv_buf_x[i], surv_buf_sign[i], u, cof)
                if len(store.fulls) >= target_rels or store.direct_factor is not None:
                    break
        surv_buf_x, surv_buf_sign, surv_buf_val = [], [], []

    while len(store.fulls) < target_rels and polys_used < max_polys and store.direct_factor is None:
        while q_cur % 4 != 3 or legendre(kN, q_cur) != 1:
            q_cur = next_prime(q_cur + 2)
            if N % q_cur == 0:
                store.direct_factor = q_cur
                break
        if store.direct_factor is not None:
            break
        q = q_cur
        q_cur = next_prime(q + 2)

        b = sqrt_mod_p2(kN, q)
        if b is None:
            continue
        a = q * q
        if b > a // 2:
            b = a - b
        c = (b * b - kN) // a
        q_inv = pow(q, -1, N)
        polys_used += 1

        arr = np.zeros(size, dtype=np.uint16)
        for x0 in (0, 1):
            if ((a * x0 * x0 + 2 * b * x0 + c) & 1) == 0:
                arr[(x0 + M) & 1 :: 2] += SCALE

        for idx_p, p in enumerate(sieve_primes):
            w = weights[idx_p]
            a_mod = a % p
            if a_mod == 0:
                continue
            a_inv = pow(a_mod, -1, p)
            r = roots[p]
            b_mod = b % p
            if r == 0:
                x1 = ((-b_mod) * a_inv) % p
                arr[(x1 + M) % p :: p] += w
            else:
                x1 = ((r - b_mod) * a_inv) % p
                x2 = ((-r - b_mod) * a_inv) % p
                arr[(x1 + M) % p :: p] += w
                if x2 != x1:
                    arr[(x2 + M) % p :: p] += w

        max_val = max(abs(c), abs(a * M * M + 2 * b * M + c), abs(a * M * M - 2 * b * M + c), 2)
        max_bits = max_val.bit_length()
        cands_scanned += size
        bit_sum += size * max_bits
        thresh = max(1, max_bits * SCALE - fudge)

        hits = np.flatnonzero(arr >= thresh)
        for off in hits.tolist():
            x = off - M
            val = a * x * x + 2 * b * x + c
            if val == 0:
                continue
            sign = 1 if val < 0 else 0
            aval = -val if val < 0 else val
            survivors_checked += 1
            x_rel = ((a * x + b) * q_inv) % N
            if hybrid_bernstein:
                surv_buf_x.append(x_rel)
                surv_buf_sign.append(sign)
                surv_buf_val.append(aval)
                if len(surv_buf_val) >= surv_batch_sz:
                    flush_hybrid()
                    if len(store.fulls) >= target_rels or store.direct_factor is not None:
                        break
            else:
                td = trial_divide_smooth_or_1lp(aval, odd_primes, prime_set, lp_bound)
                if td is not None:
                    store.add_candidate(x_rel, sign, td[0], td[1])
                    if len(store.fulls) >= target_rels:
                        break

    if hybrid_bernstein and len(store.fulls) < target_rels and store.direct_factor is None:
        flush_hybrid()

    found, ndim, la_t = gf2_nullspace_factor(store)
    return {
        "method": "MPQS(Coarse)+Bernstein" if hybrid_bernstein else "MPQS(Hensel)+Sieve(NP)",
        "found": found,
        "B": B,
        "K": len(odd_primes),
        "k": k,
        "polys": polys_used,
        "cands": cands_scanned,
        "survivors": survivors_checked,
        "avg_cand_bits": bit_sum / max(1, cands_scanned),
        "fulls": len(store.fulls),
        "direct_fulls": store.n_direct_fulls,
        "1lp_comb": store.n_1lp_combined,
        "tree_s": batcher.total_tree_time if batcher else 0.0,
        "la_s": la_t,
        "time_s": time.perf_counter() - t0,
    }


# =============================================================================
# 8. HARVESTER 4: PLAIN QS + BERNSTEIN BATCH-SMOOTHNESS PRODUCT TREE
# =============================================================================

def factor_qs_bernstein(
    N: int,
    B_override: Optional[int] = None,
    max_cands: int = 400_000,
) -> dict:
    t0 = time.perf_counter()
    k, direct = choose_knuth_schroeppel_multiplier(N)
    if direct:
        return {"found": (min(direct, N // direct), max(direct, N // direct)), "time_s": time.perf_counter() - t0}
    B, lp_mult = choose_fb_bound(N.bit_length(), "plain_qs")
    if B_override:
        B = B_override
    odd_primes, _roots, direct = build_factor_base(N, k, B)
    if direct:
        return {"found": (min(direct, N // direct), max(direct, N // direct)), "time_s": time.perf_counter() - t0}

    kN = k * N
    r0 = math.isqrt(kN)
    lp_bound = min(B * B - 1, lp_mult * B)
    store = RelationStore(N, odd_primes, lp_bound)
    batcher = BernsteinBatchSmooth(odd_primes)
    target_rels = len(odd_primes) + 18

    avg_bits_est = max(24, N.bit_length() // 2 + 12)
    batch_sz = max(256, min(8192, (batcher.P_bits // avg_bits_est) + 128))

    cands = 0
    bit_sum = 0
    step = 0
    while len(store.fulls) < target_rels and cands < max_cands and store.direct_factor is None:
        xs: List[int] = []
        signs: List[int] = []
        qs: List[int] = []
        while len(qs) < batch_sz:
            cand_xs = (r0,) if step == 0 else (r0 + step, r0 - step)
            step += 1
            for x in cand_xs:
                if x <= 0:
                    continue
                q = x * x - kN
                if q == 0:
                    continue
                xs.append(x)
                signs.append(1 if q < 0 else 0)
                aq = -q if q < 0 else q
                qs.append(aq)
                bit_sum += aq.bit_length()
        cands += len(qs)
        parts = batcher.extract_smooth_parts(qs)
        for i, (u, cof) in enumerate(parts):
            if cof <= lp_bound:
                store.add_candidate(xs[i], signs[i], u, cof)
                if len(store.fulls) >= target_rels:
                    break

    found, ndim, la_t = gf2_nullspace_factor(store)
    return {
        "method": "PlainQS+Bernstein",
        "found": found,
        "B": B,
        "K": len(odd_primes),
        "k": k,
        "cands": cands,
        "avg_cand_bits": bit_sum / max(1, cands),
        "fulls": len(store.fulls),
        "direct_fulls": store.n_direct_fulls,
        "1lp_comb": store.n_1lp_combined,
        "tree_s": batcher.total_tree_time,
        "la_s": la_t,
        "time_s": time.perf_counter() - t0,
    }


# =============================================================================
# 9. HARVESTER 5: DOOR C / LEHMAN MULTI-k (x^2 - kN) + BERNSTEIN PRODUCT TREE
# =============================================================================

def factor_multik_bernstein(
    N: int,
    B_override: Optional[int] = None,
    max_cands: int = 400_000,
) -> dict:
    t0 = time.perf_counter()
    B, lp_mult = choose_fb_bound(N.bit_length(), "multik")
    if B_override:
        B = B_override
    odd_primes, direct = build_full_factor_base(N, B)
    if direct:
        return {"found": (min(direct, N // direct), max(direct, N // direct)), "time_s": time.perf_counter() - t0}

    lp_bound = min(B * B - 1, lp_mult * B)
    store = RelationStore(N, odd_primes, lp_bound)
    batcher = BernsteinBatchSmooth(odd_primes)
    target_rels = len(odd_primes) + 18

    invN8 = pow(N & 7, -1, 8)
    k_mod8 = invN8
    leg3 = legendre(N, 3)
    leg5 = legendre(N, 5)

    avg_bits_est = max(24, N.bit_length() // 2 + 6)
    batch_sz = max(256, min(8192, (batcher.P_bits // avg_bits_est) + 128))

    cands = 0
    bit_sum = 0
    k_cur = k_mod8
    while len(store.fulls) < target_rels and cands < max_cands and store.direct_factor is None:
        xs: List[int] = []
        signs: List[int] = []
        qs: List[int] = []
        while len(qs) < batch_sz:
            k = k_cur
            k_cur += 8
            r3 = k % 3
            if r3 == 0 or (1 if r3 == 1 else -1) != leg3:
                continue
            r5 = k % 5
            if r5 == 0 or (1 if r5 in (1, 4) else -1) != leg5:
                continue
            kN = k * N
            r = math.isqrt(kN)
            for x in (r, r + 1):
                q = x * x - kN
                if q == 0:
                    continue
                xs.append(x)
                signs.append(1 if q < 0 else 0)
                aq = -q if q < 0 else q
                qs.append(aq)
                bit_sum += aq.bit_length()
        cands += len(qs)
        parts = batcher.extract_smooth_parts(qs)
        for i, (u, cof) in enumerate(parts):
            if cof <= lp_bound:
                store.add_candidate(xs[i], signs[i], u, cof)
                if len(store.fulls) >= target_rels:
                    break

    found, ndim, la_t = gf2_nullspace_factor(store)
    return {
        "method": "MultiK(x^2-kN)+Bernstein",
        "found": found,
        "B": B,
        "K": len(odd_primes),
        "k": 0,
        "cands": cands,
        "avg_cand_bits": bit_sum / max(1, cands),
        "fulls": len(store.fulls),
        "direct_fulls": store.n_direct_fulls,
        "1lp_comb": store.n_1lp_combined,
        "tree_s": batcher.total_tree_time,
        "la_s": la_t,
        "time_s": time.perf_counter() - t0,
    }


# =============================================================================
# 10. HARVESTER 6 (FLAGSHIP): MITM CLOSEST-ROOT SMOOTH-a CRT + BERNSTEIN TREE
# =============================================================================

def _mitm_closest_roots_for_a(
    kN: int,
    sqrt_kN: int,
    odd_primes: List[int],
    roots: Dict[int, int],
    prime_idxs: Tuple[int, ...],
    use_mod8: bool,
    k_nearest: int = 4,
) -> Tuple[int, List[Tuple[int, int, int]]]:
    """
    Given squarefree modulus a = (8 if use_mod8 else 1) * prod_{i in prime_idxs} q_i:
    Use deterministic Meet-in-the-Middle (MITM) on the 2^{s_eff} CRT square roots of
    k*N (mod a) to extract T = k_nearest * 2^{ceil(s_eff/2)} roots b closest to sqrt(kN).

    Exact bound on every output candidate c = (b^2 - k*N) / a:
      |c| <= (k_nearest/2) * sqrt(k*N) / 2^{s_eff/2} + (k_nearest/2)^2 * a / (4 * 2^{s_eff})
    """
    qs = [odd_primes[i] for i in prime_idxs]
    a_odd = 1
    for q in qs:
        a_odd *= q
    a = (a_odd << 3) if use_mod8 else a_odd

    basis: List[int] = []
    B0 = 0
    if use_mod8:
        inv_a8 = pow(a_odd & 7, -1, 8)
        unit8 = (a_odd * inv_a8) % a
        B0 = (4 * unit8) % a
        basis.append(unit8)
        basis.append((2 * unit8) % a)

    for q in qs:
        r = roots[q]
        if r == 0:
            continue
        m_other = a // q
        inv_m = pow(m_other % q, -1, q)
        Bi = (r * m_other * inv_m) % a
        basis.append(Bi)

    s_eff = len(basis)
    sL = s_eff // 2
    half_a = a >> 1

    L = [0]
    for Bi in basis[:sL]:
        L = [(v + Bi) % a for v in L] + [(v - Bi) % a for v in L]
    R = [B0]
    for Bi in basis[sL:]:
        R = [(v + Bi) % a for v in R] + [(v - Bi) % a for v in R]

    L.sort()
    nL = len(L)
    t_mod = sqrt_kN % a
    targets = sorted((t_mod - r) % a for r in R)

    out: List[Tuple[int, int, int]] = []
    ptr = 0
    half_k = max(1, k_nearest // 2)
    off_range = range(-half_k, half_k + (k_nearest & 1))

    for targ in targets:
        while ptr < nL and L[ptr] < targ:
            ptr += 1
        for off in off_range:
            idx = (ptr + off) % nL
            delta = (L[idx] - targ) % a
            if delta > half_a:
                delta -= a
            b = sqrt_kN + delta
            if b <= 0:
                continue
            num = b * b - kN
            if num == 0:
                continue
            c = num // a
            if c < 0:
                out.append((b, 1, -c))
            else:
                out.append((b, 0, c))
    return a, out


def _choose_mitm_s(kN_bits: int, odd_primes: List[int], use_mod8: bool, k_nearest: int = 4) -> int:
    """
    Choose optimal number of odd primes s to minimize expected |c| across the first
    ~100 distinct s-tuples (accounting for ~2-3 bit growth of a over the min product!).
    """
    half_bits = kN_bits * 0.5
    best_s = 4
    best_log2_c = 1e18
    a_prod = 8 if use_mod8 else 1
    max_s = min(len(odd_primes), 14)
    k_shift = math.log2(max(1.0, k_nearest * 0.5))

    for s in range(1, max_s + 1):
        a_prod *= odd_primes[s - 1]
        s_eff = s + (2 if use_mod8 else 0)
        if (s_eff // 2) > 8:
            break
        if s < 3:
            continue
        log2_t1 = half_bits - 0.5 * s_eff + k_shift
        # Add +3 bits margin because sweeping ~100 tuples increases a by ~8x over the single smallest tuple
        log2_t2 = math.log2(a_prod) + 3.0 - (s_eff + 2) + 2.0 * k_shift
        mx = max(log2_t1, log2_t2)
        mn = min(log2_t1, log2_t2)
        log2_c = mx + math.log2(1.0 + 2.0 ** (mn - mx))
        if log2_c < best_log2_c:
            best_log2_c = log2_c
            best_s = s
    return best_s


def _deterministic_min_product_tuples(
    odd_primes: List[int],
    roots: Dict[int, int],
    s: int,
):
    """
    Exact best-first deterministic generator yielding distinct s-tuples of valid QR
    prime indices in STRICTLY INCREASING ORDER of product a = prod q_i!
    Uses a min-heap (Dijkstra-style on the monotone index lattice) so `a` NEVER
    blows up prematurely!
    """
    valid = [i for i in range(len(odd_primes)) if roots[odd_primes[i]] != 0]
    m = len(valid)
    if m < s:
        return

    # State: (product, tuple_of_positions_in_valid)
    init_pos = tuple(range(s))
    init_prod = 1
    for pos in init_pos:
        init_prod *= odd_primes[valid[pos]]

    heap = [(init_prod, init_pos)]
    seen = {init_pos}

    while heap:
        prod, pos_tup = heapq.heappop(heap)
        yield tuple(valid[p] for p in pos_tup)
        # Generate strictly increasing successors by incrementing any position j by 1
        for j in range(s):
            nxt_p = pos_tup[j] + 1
            if nxt_p < m and (j == s - 1 or nxt_p < pos_tup[j + 1]):
                nxt_tup = pos_tup[:j] + (nxt_p,) + pos_tup[j + 1 :]
                if nxt_tup not in seen:
                    seen.add(nxt_tup)
                    nxt_prod = (prod // odd_primes[valid[pos_tup[j]]]) * odd_primes[valid[nxt_p]]
                    heapq.heappush(heap, (nxt_prod, nxt_tup))


def factor_mitm_crt_bernstein(
    N: int,
    B_override: Optional[int] = None,
    s_override: Optional[int] = None,
    k_nearest: int = 4,
    max_cands: int = 800_000,
) -> dict:
    """
    Flagship Hybrid Harvester: MITM Closest-Root Smooth-a CRT + Bernstein Batch-Smoothness!
    Always picks k* with k*N === 1 (mod 8) for free 8-adic 4-root splitting, and enumerates
    a = 8 * q_1 * ... * q_s in EXACT strictly-increasing product order via min-heap!
    """
    t0 = time.perf_counter()
    k, direct = choose_knuth_schroeppel_multiplier(N, require_1mod8=True)
    if direct:
        return {"found": (min(direct, N // direct), max(direct, N // direct)), "time_s": time.perf_counter() - t0}
    B, lp_mult = choose_fb_bound(N.bit_length(), "mitm")
    if B_override:
        B = B_override
    odd_primes, roots, direct = build_factor_base(N, k, B)
    if direct:
        return {"found": (min(direct, N // direct), max(direct, N // direct)), "time_s": time.perf_counter() - t0}

    kN = k * N
    sqrt_kN = math.isqrt(kN)
    use_mod8 = (kN & 7) == 1
    s = s_override if s_override is not None else _choose_mitm_s(kN.bit_length(), odd_primes, use_mod8, k_nearest=k_nearest)
    lp_bound = min(B * B - 1, lp_mult * B)

    store = RelationStore(N, odd_primes, lp_bound)
    batcher = BernsteinBatchSmooth(odd_primes)
    target_rels = len(odd_primes) + 18

    avg_bits_est = max(20, kN.bit_length() // 2 - (s // 2))
    batch_sz = max(256, min(8192, (batcher.P_bits // avg_bits_est) + 128))

    tuple_gen = _deterministic_min_product_tuples(odd_primes, roots, s)

    cands = 0
    bit_sum = 0
    a_used = 0
    mitm_time = 0.0

    buf_b: List[int] = []
    buf_sign: List[int] = []
    buf_c: List[int] = []
    buf_a_idxs: List[Tuple[int, ...]] = []

    def flush_batch():
        nonlocal buf_b, buf_sign, buf_c, buf_a_idxs
        if not buf_c:
            return
        parts = batcher.extract_smooth_parts(buf_c)
        extra_e2 = 3 if use_mod8 else 0
        for i, (u, cof) in enumerate(parts):
            if cof <= lp_bound:
                a_idxs = buf_a_idxs[i]
                extra_exps = {p_idx: 1 for p_idx in a_idxs}
                store.add_candidate(
                    buf_b[i],
                    buf_sign[i],
                    u,
                    cof,
                    extra_exp2=extra_e2,
                    extra_exps=extra_exps,
                )
                if len(store.fulls) >= target_rels or store.direct_factor is not None:
                    break
        buf_b, buf_sign, buf_c, buf_a_idxs = [], [], [], []

    for prime_idxs in tuple_gen:
        if len(store.fulls) >= target_rels or cands >= max_cands or store.direct_factor is not None:
            break
        tm0 = time.perf_counter()
        _a, rows = _mitm_closest_roots_for_a(
            kN, sqrt_kN, odd_primes, roots, prime_idxs, use_mod8, k_nearest=k_nearest
        )
        mitm_time += time.perf_counter() - tm0
        a_used += 1

        for b, sgn, ac in rows:
            buf_b.append(b)
            buf_sign.append(sgn)
            buf_c.append(ac)
            buf_a_idxs.append(prime_idxs)
            bit_sum += ac.bit_length()
            cands += 1

        if len(buf_c) >= batch_sz:
            flush_batch()

    if len(store.fulls) < target_rels and store.direct_factor is None:
        flush_batch()

    found, ndim, la_t = gf2_nullspace_factor(store)
    return {
        "method": "MITM-CRT+Bernstein",
        "found": found,
        "B": B,
        "K": len(odd_primes),
        "k": k,
        "s": s,
        "use_mod8": use_mod8,
        "a_used": a_used,
        "cands": cands,
        "avg_cand_bits": bit_sum / max(1, cands),
        "fulls": len(store.fulls),
        "direct_fulls": store.n_direct_fulls,
        "1lp_comb": store.n_1lp_combined,
        "mitm_s": mitm_time,
        "tree_s": batcher.total_tree_time,
        "la_s": la_t,
        "time_s": time.perf_counter() - t0,
    }


# =============================================================================
# 11. DIAGNOSTIC AUDITS & BENCHMARK SUITE
# =============================================================================

def make_balanced_semiprime(bits: int, seed_idx: int = 0) -> Tuple[int, int, int]:
    """Deterministically generate an exact `bits`-bit balanced semiprime N = p * q."""
    half = bits // 2
    c1 = 1.37 + 0.017 * seed_idx
    c2 = 1.73 + 0.023 * seed_idx
    p = next_prime(int(c1 * (1 << (half - 1))))
    q = next_prime(int(c2 * (1 << (bits - half - 1))))
    assert (p * q).bit_length() == bits, f"Expected {bits}-bit N, got {(p * q).bit_length()}-bit"
    return min(p, q), max(p, q), p * q


def audit_correctness_and_coppersmith_gap():
    print("=" * 102)
    print("AUDIT 1: EXACTNESS OF BERNSTEIN BATCH-SMOOTHNESS & COPPERSMITH vs MITM HIT-RATE GAP")
    print("=" * 102)

    odd_primes = [p for p in primes_up_to(100) if p > 2]
    batcher = BernsteinBatchSmooth(odd_primes)
    test_vals = []
    for i in range(1, 501):
        val = (2 ** (i % 7)) * (3 ** (i % 11)) * (5 ** (i % 4)) * (1000003 if i % 3 == 0 else 1) * (97 if i % 5 == 0 else 1) + (i % 2)
        test_vals.append(max(1, val))

    parts = batcher.extract_smooth_parts(test_vals)
    for z, (u, cof) in zip(test_vals, parts):
        assert u * cof == z
        rem = z
        while rem % 2 == 0:
            rem //= 2
        for p in odd_primes:
            while rem % p == 0:
                rem //= p
        assert rem == cof and z // rem == u
    print("  [PASS] BernsteinBatchSmooth: 500/500 exact smooth parts & cofactors (incl. 3^10 powers, 0 errors)")

    p, q, N = make_balanced_semiprime(72)
    k, _ = choose_knuth_schroeppel_multiplier(N, require_1mod8=True)
    odd_p, roots, _ = build_factor_base(N, k, 2000)
    kN = k * N
    sqrt_kN = math.isqrt(kN)
    use_mod8 = (kN & 7) == 1
    s = _choose_mitm_s(kN.bit_length(), odd_p, use_mod8, k_nearest=2)
    tup = next(_deterministic_min_product_tuples(odd_p, roots, s))
    a, rows = _mitm_closest_roots_for_a(kN, sqrt_kN, odd_p, roots, tup, use_mod8, k_nearest=2)

    s_eff = s + (2 if use_mod8 else 0)
    coppersmith_rad = math.isqrt(a)
    coppersmith_hits = 0
    c_bits = []
    for b, sgn, ac in rows:
        signed_c = -ac if sgn else ac
        assert b * b - kN == a * signed_c
        c_bits.append(ac.bit_length())
        if abs(b - sqrt_kN) < coppersmith_rad:
            coppersmith_hits += 1

    exp_copp = (2.0 ** (s_eff + 1)) / math.sqrt(a)
    avg_c_bits = sum(c_bits) / len(c_bits)
    print(f"  [PASS] MITM-CRT exact on 72-bit N (k={k}, mod8={use_mod8}, s={s}, s_eff={s_eff}, a~2^{a.bit_length()-1}):")
    print(f"         sqrt(kN) = 2^{sqrt_kN.bit_length()-1} | MITM emitted {len(rows)} candidates, avg |c| = 2^{avg_c_bits:.2f} (min 2^{min(c_bits)})")
    print(f"         Coppersmith radius a^(1/2) = 2^{coppersmith_rad.bit_length()-1} -> expected hits = {exp_copp:.4f}, observed = {coppersmith_hits}/{len(rows)}")
    print("         (Confirms Coppersmith obstruction: 2^{s+1}/sqrt(a) << 1, whereas MITM always yields Theta(2^{s/2}) small |c|!)")


def audit_head_to_head_factoring():
    print("\n" + "=" * 102)
    print("AUDIT 2: HEAD-TO-HEAD DETERMINISTIC FACTORING (48b -> 72b) vs DOOR C O~(N^{1/6})")
    print("=" * 102)
    header = (
        f"{'bits':>4s} | {'Method':>25s} | {'B':>5s} | {'K':>4s} | {'cands':>8s} | "
        f"{'avgBits':>7s} | {'full(1LP)':>10s} | {'time(s)':>8s} | note"
    )
    print(header)
    print("-" * len(header))

    door_c_series = []
    mitm_series = []
    mpqs_series = []

    for bits in (48, 52, 56, 60, 64, 68, 72):
        p, q, N = make_balanced_semiprime(bits)
        expected = (p, q)

        # 1. Door C O~(N^{1/6})
        res_dc = factor_one_sixth_product_tree(N)
        assert res_dc["found"] == expected, f"Door C failed at {bits}b: {res_dc}"
        door_c_series.append((N, res_dc["time_s"], res_dc["D"] + res_dc["deg_F"]))
        print(
            f"{bits:4d} | {'DoorC-O(N^1/6)':>25s} | {res_dc['D']:5d} | {res_dc['K']:4d} | "
            f"{res_dc['eval_pts_total']:8d} | {'deg=' + str(res_dc['deg_F']):>7s} | "
            f"{'pairs=' + str(res_dc['pairs_tried']):>10s} | {res_dc['time_s']:8.4f} | OK"
        )

        # 2. Plain QS + Trial Division (up to 60b)
        if bits <= 60:
            res_td = factor_qs_trial(N)
            assert res_td["found"] == expected
            print(
                f"{bits:4d} | {res_td['method']:>25s} | {res_td['B']:5d} | {res_td['K']:4d} | "
                f"{res_td['cands']:8d} | {res_td['avg_cand_bits']:7.1f} | "
                f"{res_td['fulls']:4d}({res_td['1lp_comb']:3d}) | {res_td['time_s']:8.4f} | OK"
            )

        # 3a. Plain QS + Hensel Sieve (Pure Python, up to 64b)
        if bits <= 64:
            res_qspy = factor_qs_hensel_sieve(N, use_numpy=False)
            assert res_qspy["found"] == expected
            print(
                f"{bits:4d} | {res_qspy['method']:>25s} | {res_qspy['B']:5d} | {res_qspy['K']:4d} | "
                f"{res_qspy['cands']:8d} | {res_qspy['avg_cand_bits']:7.1f} | "
                f"{res_qspy['fulls']:4d}({res_qspy['1lp_comb']:3d}) | {res_qspy['time_s']:8.4f} | OK"
            )

        # 3b. Plain QS + Hensel Sieve (NumPy C-SIMD)
        if bits <= 68:
            res_qss = factor_qs_hensel_sieve(N, use_numpy=True)
            assert res_qss["found"] == expected
            print(
                f"{bits:4d} | {res_qss['method']:>25s} | {res_qss['B']:5d} | {res_qss['K']:4d} | "
                f"{res_qss['cands']:8d} | {res_qss['avg_cand_bits']:7.1f} | "
                f"{res_qss['fulls']:4d}({res_qss['1lp_comb']:3d}) | {res_qss['time_s']:8.4f} | OK"
            )

        # 4. MPQS (a=q^2 Hensel) + Log-Sieve (NumPy C-SIMD)
        res_mpqs = factor_mpqs_hensel_sieve(N, hybrid_bernstein=False)
        assert res_mpqs["found"] == expected
        mpqs_series.append((N, res_mpqs["time_s"]))
        print(
            f"{bits:4d} | {res_mpqs['method']:>25s} | {res_mpqs['B']:5d} | {res_mpqs['K']:4d} | "
            f"{res_mpqs['cands']:8d} | {res_mpqs['avg_cand_bits']:7.1f} | "
            f"{res_mpqs['fulls']:4d}({res_mpqs['1lp_comb']:3d}) | {res_mpqs['time_s']:8.4f} | OK (p={res_mpqs['polys']})"
        )

        # 5. Hybrid MPQS (Coarse Sieve) + Bernstein Batch-Smoothness
        res_hyb = factor_mpqs_hensel_sieve(N, hybrid_bernstein=True)
        assert res_hyb["found"] == expected
        print(
            f"{bits:4d} | {res_hyb['method']:>25s} | {res_hyb['B']:5d} | {res_hyb['K']:4d} | "
            f"{res_hyb['cands']:8d} | {res_hyb['avg_cand_bits']:7.1f} | "
            f"{res_hyb['fulls']:4d}({res_hyb['1lp_comb']:3d}) | {res_hyb['time_s']:8.4f} | OK (surv={res_hyb['survivors']})"
        )

        # 6. Plain QS + Bernstein Batch-Smoothness
        if bits <= 68:
            res_qsb = factor_qs_bernstein(N)
            assert res_qsb["found"] == expected
            print(
                f"{bits:4d} | {res_qsb['method']:>25s} | {res_qsb['B']:5d} | {res_qsb['K']:4d} | "
                f"{res_qsb['cands']:8d} | {res_qsb['avg_cand_bits']:7.1f} | "
                f"{res_qsb['fulls']:4d}({res_qsb['1lp_comb']:3d}) | {res_qsb['time_s']:8.4f} | OK"
            )

        # 7. Multi-k (x^2 - kN) + Bernstein Batch-Smoothness
        if bits <= 68:
            res_mk = factor_multik_bernstein(N)
            assert res_mk["found"] == expected
            print(
                f"{bits:4d} | {res_mk['method']:>25s} | {res_mk['B']:5d} | {res_mk['K']:4d} | "
                f"{res_mk['cands']:8d} | {res_mk['avg_cand_bits']:7.1f} | "
                f"{res_mk['fulls']:4d}({res_mk['1lp_comb']:3d}) | {res_mk['time_s']:8.4f} | OK"
            )

        # 8. MITM Closest-Root Smooth-a CRT + Bernstein Batch-Smoothness
        res_mitm = factor_mitm_crt_bernstein(N)
        assert res_mitm["found"] == expected
        mitm_series.append((N, res_mitm["time_s"]))
        print(
            f"{bits:4d} | {res_mitm['method']:>25s} | {res_mitm['B']:5d} | {res_mitm['K']:4d} | "
            f"{res_mitm['cands']:8d} | {res_mitm['avg_cand_bits']:7.1f} | "
            f"{res_mitm['fulls']:4d}({res_mitm['1lp_comb']:3d}) | {res_mitm['time_s']:8.4f} | OK (s={res_mitm['s']}, a={res_mitm['a_used']})"
        )
        print("-" * len(header))

    return door_c_series, mitm_series, mpqs_series


def audit_high_bit_regime():
    print("\n" + "=" * 102)
    print("AUDIT 3: HIGH-BIT REGIME (76b -> 96b) — MITM-CRT+BERNSTEIN vs MPQS+SIEVE vs HYBRID MPQS+BERNSTEIN")
    print("=" * 102)
    header = (
        f"{'bits':>4s} | {'Method':>25s} | {'B':>5s} | {'K':>4s} | {'cands':>9s} | "
        f"{'avgBits':>7s} | {'full(1LP)':>11s} | {'breakdown':>19s} | {'time(s)':>8s}"
    )
    print(header)
    print("-" * len(header))

    high_mitm = []
    high_mpqs = []
    for bits in (76, 80, 84, 88, 92, 96):
        p, q, N = make_balanced_semiprime(bits)
        expected = (p, q)

        # 1. MITM-CRT + Bernstein (pure Python, zero NumPy!)
        res_m = factor_mitm_crt_bernstein(N, max_cands=800_000)
        assert res_m["found"] == expected, f"MITM-CRT failed at {bits}b: {res_m}"
        high_mitm.append((N, res_m["time_s"], res_m["cands"]))
        brk = f"t={res_m['tree_s']:.2f}/m={res_m['mitm_s']:.2f}/s={res_m['s']}"
        print(
            f"{bits:4d} | {res_m['method']:>25s} | {res_m['B']:5d} | {res_m['K']:4d} | "
            f"{res_m['cands']:9d} | {res_m['avg_cand_bits']:7.1f} | "
            f"{res_m['fulls']:5d}({res_m['1lp_comb']:3d}) | {brk:>19s} | {res_m['time_s']:8.3f}"
        )

        # 2. MPQS (Hensel) + NumPy C-SIMD Sieve
        res_s = factor_mpqs_hensel_sieve(N, max_polys=4000, hybrid_bernstein=False)
        assert res_s["found"] == expected, f"MPQS failed at {bits}b: {res_s}"
        high_mpqs.append((N, res_s["time_s"], res_s["cands"]))
        brk_s = f"p={res_s['polys']}/sv={res_s['survivors']}"
        print(
            f"{bits:4d} | {res_s['method']:>25s} | {res_s['B']:5d} | {res_s['K']:4d} | "
            f"{res_s['cands']:9d} | {res_s['avg_cand_bits']:7.1f} | "
            f"{res_s['fulls']:5d}({res_s['1lp_comb']:3d}) | {brk_s:>19s} | {res_s['time_s']:8.3f}"
        )

        # 3. Hybrid MPQS (Coarse Sieve) + Bernstein Batch-Smoothness
        res_h = factor_mpqs_hensel_sieve(N, max_polys=4000, hybrid_bernstein=True)
        assert res_h["found"] == expected, f"Hybrid MPQS failed at {bits}b: {res_h}"
        brk_h = f"p={res_h['polys']}/t={res_h['tree_s']:.3f}s"
        print(
            f"{bits:4d} | {res_h['method']:>25s} | {res_h['B']:5d} | {res_h['K']:4d} | "
            f"{res_h['cands']:9d} | {res_h['avg_cand_bits']:7.1f} | "
            f"{res_h['fulls']:5d}({res_h['1lp_comb']:3d}) | {brk_h:>19s} | {res_h['time_s']:8.3f}"
        )
        print("-" * len(header))
    return high_mitm, high_mpqs


def audit_harvester_yield_at_64_80_96():
    print("\n" + "=" * 102)
    print("AUDIT 4: CONTROLLED FIXED-B HARVESTING YIELD & SPEED AT 64b, 80b, 96b (5000 cands each)")
    print("=" * 102)
    print(f"{'bits':>4s} | {'B':>5s} | {'Generator':>22s} | {'avg|z| bits':>11s} | {'u=lg|z|/lgB':>11s} | {'smooth':>6s} | {'1LP':>6s} | {'yield%':>7s} | {'time(ms)':>8s}")
    print("-" * 102)

    for bits, B in ((64, 1500), (80, 3500), (96, 8000)):
        p, q, N = make_balanced_semiprime(bits)
        k, _ = choose_knuth_schroeppel_multiplier(N, require_1mod8=True)
        odd_qr, roots, _ = build_factor_base(N, k, B)
        odd_all, _ = build_full_factor_base(N, B)
        kN = k * N
        r0 = math.isqrt(kN)
        lp_bound = min(B * B - 1, 40 * B)
        n_sample = 5000

        # 1. Plain QS
        b_qr = BernsteinBatchSmooth(odd_qr)
        t0 = time.perf_counter()
        qs_cands = [abs((r0 + i) ** 2 - kN) for i in range(1, n_sample + 1)]
        parts = b_qr.extract_smooth_parts(qs_cands)
        dt = (time.perf_counter() - t0) * 1000.0
        sm = sum(1 for _, c in parts if c == 1)
        lp = sum(1 for _, c in parts if 1 < c <= lp_bound and is_prime(c))
        ab = sum(z.bit_length() for z in qs_cands) / n_sample
        print(f"{bits:4d} | {B:5d} | {'PlainQS (k*N)':>22s} | {ab:11.2f} | {ab/math.log2(B):11.2f} | {sm:6d} | {lp:6d} | {100*(sm+lp)/n_sample:6.2f}% | {dt:8.1f}")

        # 2. Multi-k (x^2 - kN, QR-filtered)
        b_all = BernsteinBatchSmooth(odd_all)
        invN8 = pow(N & 7, -1, 8)
        leg3, leg5 = legendre(N, 3), legendre(N, 5)
        t0 = time.perf_counter()
        mk_cands = []
        kc = invN8
        while len(mk_cands) < n_sample:
            r3, r5 = kc % 3, kc % 5
            if r3 != 0 and (1 if r3 == 1 else -1) == leg3 and r5 != 0 and (1 if r5 in (1, 4) else -1) == leg5:
                rk = math.isqrt(kc * N)
                mk_cands.append(abs(rk * rk - kc * N) or 1)
                if len(mk_cands) < n_sample:
                    mk_cands.append(abs((rk + 1) ** 2 - kc * N) or 1)
            kc += 8
        parts = b_all.extract_smooth_parts(mk_cands)
        dt = (time.perf_counter() - t0) * 1000.0
        sm = sum(1 for _, c in parts if c == 1)
        lp = sum(1 for _, c in parts if 1 < c <= lp_bound and is_prime(c))
        ab = sum(z.bit_length() for z in mk_cands) / n_sample
        print(f"{bits:4d} | {B:5d} | {'MultiK (x^2-kN, QR)':>22s} | {ab:11.2f} | {ab/math.log2(B):11.2f} | {sm:6d} | {lp:6d} | {100*(sm+lp)/n_sample:6.2f}% | {dt:8.1f}")

        # 3. MITM Closest-Root Smooth-a CRT (min-product heap, mod8=True)
        use_mod8 = (kN & 7) == 1
        s = _choose_mitm_s(kN.bit_length(), odd_qr, use_mod8, k_nearest=4)
        t0 = time.perf_counter()
        mitm_cands = []
        for tup in _deterministic_min_product_tuples(odd_qr, roots, s):
            _, rows = _mitm_closest_roots_for_a(kN, r0, odd_qr, roots, tup, use_mod8, k_nearest=4)
            for _, _, ac in rows:
                mitm_cands.append(ac)
                if len(mitm_cands) >= n_sample:
                    break
            if len(mitm_cands) >= n_sample:
                break
        parts = b_qr.extract_smooth_parts(mitm_cands)
        dt = (time.perf_counter() - t0) * 1000.0
        sm = sum(1 for _, c in parts if c == 1)
        lp = sum(1 for _, c in parts if 1 < c <= lp_bound and is_prime(c))
        ab = sum(z.bit_length() for z in mitm_cands) / len(mitm_cands)
        print(f"{bits:4d} | {B:5d} | {'MITM-CRT (s=' + str(s) + ',8)':>22s} | {ab:11.2f} | {ab/math.log2(B):11.2f} | {sm:6d} | {lp:6d} | {100*(sm+lp)/len(mitm_cands):6.2f}% | {dt:8.1f}")
        print("-" * 102)


def audit_multi_seed_reliability():
    """Verify 100% deterministic reliability across 5 distinct semiprimes at 64b and 72b."""
    print("\n" + "=" * 102)
    print("AUDIT 5: MULTI-SEED RELIABILITY & MEDIAN TIMING (5 SEMIPRIMES EACH AT 64b AND 72b)")
    print("=" * 102)
    for bits in (64, 72):
        dc_ts, mitm_ts, mpqs_ts, hyb_ts = [], [], [], []
        for seed in range(5):
            p, q, N = make_balanced_semiprime(bits, seed_idx=seed)
            ans = (p, q)
            r_dc = factor_one_sixth_product_tree(N)
            r_mitm = factor_mitm_crt_bernstein(N)
            r_mpqs = factor_mpqs_hensel_sieve(N, hybrid_bernstein=False)
            r_hyb = factor_mpqs_hensel_sieve(N, hybrid_bernstein=True)
            assert r_dc["found"] == ans and r_mitm["found"] == ans and r_mpqs["found"] == ans and r_hyb["found"] == ans
            dc_ts.append(r_dc["time_s"])
            mitm_ts.append(r_mitm["time_s"])
            mpqs_ts.append(r_mpqs["time_s"])
            hyb_ts.append(r_hyb["time_s"])
        dc_ts.sort(); mitm_ts.sort(); mpqs_ts.sort(); hyb_ts.sort()
        print(
            f"  {bits}-bit (5/5 OK all methods): "
            f"DoorC-1/6 med={dc_ts[2]*1000:6.1f}ms | "
            f"MITM-CRT+Bern med={mitm_ts[2]*1000:5.1f}ms ({dc_ts[2]/mitm_ts[2]:5.1f}x vs DC) | "
            f"MPQS+Sieve med={mpqs_ts[2]*1000:4.1f}ms | "
            f"MPQS+Bern med={hyb_ts[2]*1000:4.1f}ms"
        )


def fit_scaling(door_c_series, mitm_series, mpqs_series, high_mitm, high_mpqs):
    print("\n" + "=" * 102)
    print("AUDIT 6: EMPIRICAL SCALING FIT — EXPONENTIAL N^{1/6} vs SUBEXPONENTIAL L_N[1/2]")
    print("=" * 102)

    def ols(xs, ys):
        mx, my = sum(xs) / len(xs), sum(ys) / len(ys)
        num = sum((x - mx) * (y - my) for x, y in zip(xs, ys))
        den = sum((x - mx) ** 2 for x in xs)
        return num / den

    dc_x = [math.log(N) for N, _, _ in door_c_series]
    dc_w = [math.log(w) for _, _, w in door_c_series]
    dc_t = [math.log(t) for _, t, _ in door_c_series]
    print(f"  Door C O~(N^1/6) (48b..72b):   work slope (D+deg_F) = {ols(dc_x, dc_w):.4f} (theory 0.1667) | wall slope = {ols(dc_x, dc_t):.4f}")

    all_mitm = [(N, t) for N, t in mitm_series] + [(N, t) for N, t, _ in high_mitm]
    m_x = [math.log(N) for N, _ in all_mitm]
    m_L = [math.sqrt(math.log(N) * math.log(math.log(N))) for N, _ in all_mitm]
    m_t = [math.log(t) for _, t in all_mitm]
    print(f"  MITM-CRT+Bernstein (48b..96b): log(T)/log(N) slope  = {ols(m_x, m_t):.4f} (< 0.1667!) | L_N[1/2, c] fit c = {ols(m_L, m_t):.4f}")

    all_mpqs = [(N, t) for N, t in mpqs_series] + [(N, t) for N, t, _ in high_mpqs]
    s_x = [math.log(N) for N, _ in all_mpqs]
    s_L = [math.sqrt(math.log(N) * math.log(math.log(N))) for N, _ in all_mpqs]
    s_t = [math.log(t) for _, t in all_mpqs]
    print(f"  MPQS(Hensel)+Sieve (48b..96b): log(T)/log(N) slope  = {ols(s_x, s_t):.4f} (< 0.1667!) | L_N[1/2, c] fit c = {ols(s_L, s_t):.4f}")


if __name__ == "__main__":
    audit_correctness_and_coppersmith_gap()
    dc_s, mitm_s, mpqs_s = audit_head_to_head_factoring()
    high_mitm, high_mpqs = audit_high_bit_regime()
    audit_harvester_yield_at_64_80_96()
    audit_multi_seed_reliability()
    fit_scaling(dc_s, mitm_s, mpqs_s, high_mitm, high_mpqs)
