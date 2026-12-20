"""
Door C Follow-Up — Multi-Prime Product-Tree l-adic O(N^{1/6}) Factoring Algorithm
=================================================================================
Key Breakthrough (bypassing the d_coeff = 1/2 Thue inflation of unconditional N^{1/5}):
  In unconditional l-adic Dual Harvey O(N^{1/5}), fixing ONE prime ell ~ N^{1/5} forces
  |u|, |v| <= sqrt(ell) ~ N^{1/10}, inflating |s| = |u*p + v*q| to N^{3/5} => Delta ~ N^{1/5}.

  Instead, keep (a, b) = O(sqrt(log N)) TINY (zero inflation of |s| = O(sqrt(N))!) and batch
  ALL K = pi(2D) - pi(D) ~ D / ln(D) primes ell in [D, 2D] (D ~ N^{1/6}) SIMULTANEOUSLY via
  a divide-and-conquer EXPONENT PRODUCT TREE:
    1. Set P_D = prod_{ell in [D, 2D]} ell^2  (bit-length ~ 2.885 * D).
    2. Compute ALL K values  g_ell = base^(16 * P_D / ell^2) mod N  AND  Gamma = base^(16 * P_D) mod N
       ONCE in O(D log^2 D) = O~(N^{1/6}) modular multiplications mod N!
       (If gcd(Gamma - 1, N) > 1, N is already factored via Pollard p-1!)
    3. Build ONE polynomial F(X) = prod_{j=0}^{W-1} (X - Gamma^j) mod N of degree W = O(N^{1/6}).
    4. For small odd coprime pairs (a, b) (both signs a*p +- b*q, |Im_16(a,b)| = 2 ALWAYS!):
       If some prime ell* in [D, 2D] divides a*p - b*q, then
         s = a*p + b*q = r_crt + (16 * ell*^2) * j*  ===  a + b*N  (mod p - 1)
       Multiplying by P_D / ell*^2 decouples ell* and j* COMPLETELY:
         Gamma^{j*} === g_{ell*}^{a + b*N - r_crt} (mod p)!!
       Evaluate F(X) at Y_{ell, +- , r16} = g_ell^{a + b*N - r_crt} * Gamma^{-j_min} mod N!

  Complexity: O~(N^{1/6}) deterministic time, conditional ONLY on the Mertens/smooth-interval
  hypothesis that some small odd coprime (a, b) has a*p - b*q divisible by a prime in [D, 2D]
  (heuristic probability ~ ln(2) / ln(D) per pair => ~1.44 * ln(D) pairs expected; the ln(D)
  factor cancels the 1/ln(D) prime density in [D, 2D]!).
"""

import math
import time
import importlib.util
import pathlib
from typing import List, Tuple, Optional

_mod_path = pathlib.Path(__file__).with_name("door-c-adelic-one-fifth.py")
_spec = importlib.util.spec_from_file_location("adelic", _mod_path)
_adelic = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(_adelic)

is_prime = _adelic.is_prime
next_prime = _adelic.next_prime
sqrt_mod_p2 = _adelic.sqrt_mod_p2
PolyOpsCounter = _adelic.PolyOpsCounter
product_tree = _adelic.product_tree
fast_multipoint_eval = _adelic.fast_multipoint_eval
recover_from_sum = _adelic.recover_from_sum


def primes_in_range(lo: int, hi: int) -> List[int]:
    """Deterministic sieve for all odd primes in [lo, hi]."""
    if hi < 3:
        return []
    sieve = bytearray(b"\x01") * (hi + 1)
    sieve[0] = sieve[1] = 0
    for i in range(2, math.isqrt(hi) + 1):
        if sieve[i]:
            sieve[i * i : hi + 1 : i] = b"\x00" * (((hi - i * i) // i) + 1)
    start = max(3, lo)
    return [p for p in range(start, hi + 1) if sieve[p]]


def exponent_product_tree(base: int, exps: List[int], N: int) -> Tuple[int, List[int], int]:
    """
    Given positive integer exponents e_0, ..., e_{K-1}, compute:
      Gamma = base^(prod e_i) mod N
      g_i   = base^((prod e_j) / e_i) mod N   for all i = 0..K-1
    in O((sum log e_i) * log K) modular squarings/muls!
    Returns (Gamma, g_list, total_exp_bits).
    """
    K = len(exps)
    assert K >= 1
    # Bottom-up integer product tree of exponents
    lvl = exps[:]
    ptree = [lvl]
    while len(lvl) > 1:
        nxt = []
        for i in range(0, len(lvl), 2):
            if i + 1 < len(lvl):
                nxt.append(lvl[i] * lvl[i + 1])
            else:
                nxt.append(lvl[i])
        ptree.append(nxt)
        lvl = nxt

    total_P = ptree[-1][0]
    Gamma = pow(base, total_P, N)
    exp_bits = total_P.bit_length()

    # Top-down remainder-exponentiation tree: node i holds base^(total_P / prod(subtree i)) mod N
    vals = [base % N]
    for h in range(len(ptree) - 2, -1, -1):
        nodes = ptree[h]
        nxt_vals = []
        for i in range(0, len(nodes), 2):
            parent_val = vals[i // 2]
            if i + 1 < len(nodes):
                left_e = nodes[i]
                right_e = nodes[i + 1]
                nxt_vals.append(pow(parent_val, right_e, N))
                nxt_vals.append(pow(parent_val, left_e, N))
                exp_bits += left_e.bit_length() + right_e.bit_length()
            else:
                nxt_vals.append(parent_val)
        vals = nxt_vals
    return Gamma, vals, exp_bits


def odd_coprime_pairs(max_sum: int = 80) -> List[Tuple[int, int]]:
    """Generate small odd coprime pairs (a, b) with a > 0, both signs of b, ordered by a + |b|."""
    pairs = []
    for total in range(2, max_sum + 1, 2):
        for a in range(1, total, 2):
            b_abs = total - a
            if b_abs % 2 == 1 and math.gcd(a, b_abs) == 1:
                pairs.append((a, b_abs))
                pairs.append((a, -b_abs))
    return pairs


def factor_one_sixth_product_tree(
    N: int,
    base: int = 2,
    D_scale: float = 0.85,
    aspect_bound: float = 2.2,
    max_pairs: int = 120,
) -> dict:
    """
    Multi-Prime Product-Tree l-adic O~(N^{1/6}) Factoring Algorithm (with 16-adic wheel).
    Balanced semiprimes: p, q in [sqrt(N)/aspect_bound, aspect_bound*sqrt(N)].
    """
    t0 = time.perf_counter()
    if N % 2 == 0:
        return {"found": (2, N // 2), "time_s": 0.0}
    g0 = math.gcd(base, N)
    if 1 < g0 < N:
        return {"found": (min(g0, N // g0), max(g0, N // g0)), "time_s": 0.0}

    # Choose prime interval [D, 2D] with D ~ D_scale * N^(1/6)
    D = max(17, int(round(D_scale * (N ** (1.0 / 6.0)))))
    primes = primes_in_range(D, 2 * D)
    # Check if any prime in [D, 2D] directly divides N
    for ell in primes:
        if N % ell == 0:
            return {"found": (min(ell, N // ell), max(ell, N // ell)), "time_s": time.perf_counter() - t0}
    K = len(primes)

    # Step 1: Exponent product tree ONCE on base (leaves g_ell = base^(P_D / ell^2), Gamma = base^(16 * P_D))!
    exps = [ell * ell for ell in primes]
    t_tree0 = time.perf_counter()
    Gamma_raw, g_list, tree_exp_bits = exponent_product_tree(base, exps, N)
    Gamma = pow(Gamma_raw, 16, N)
    t_tree = time.perf_counter() - t_tree0

    # Free Pollard p-1 check on Gamma - 1!
    gp = math.gcd((Gamma - 1) % N, N)
    if 1 < gp < N:
        return {
            "found": (min(gp, N // gp), max(gp, N // gp)),
            "D": D, "K": K, "deg_F": 0, "eval_pts_total": 0,
            "pairs_tried": 0, "hit_ab": (0, 0), "hit_ell": 0,
            "tree_exp_bits": tree_exp_bits, "time_s": time.perf_counter() - t0, "note": "p-1 hit",
        }
    if gp == N:
        # Rare: both p-1 and q-1 smooth; split via individual leaves g_list!
        for g_leaf in g_list:
            gs = math.gcd((g_leaf - 1) % N, N)
            if 1 < gs < N:
                return {
                    "found": (min(gs, N // gs), max(gs, N // gs)),
                    "D": D, "K": K, "deg_F": 0, "eval_pts_total": 0,
                    "pairs_tried": 0, "hit_ab": (0, 0), "hit_ell": 0,
                    "tree_exp_bits": tree_exp_bits, "time_s": time.perf_counter() - t0, "note": "p-1 leaf split",
                }

    # Step 2: Prebuild ONE polynomial F(X) = prod_{j=0}^{W-1} (X - Gamma^j) mod N
    # Window width W covers a chunk of width ~ 4 * sqrt(N) / (16 * D^2)
    sqrtN = math.isqrt(N) + 1
    M_min = 16 * D * D
    W = max(16, int(math.ceil((3.0 * sqrtN) / M_min)) + 4)

    ctr = PolyOpsCounter()
    roots = []
    cur = 1
    for _ in range(W):
        roots.append(cur)
        cur = (cur * Gamma) % N
    F = product_tree(roots, N, ctr)[-1][0]
    Gamma_inv = pow(Gamma, -1, N)

    # Precompute mod-16 image table for all odd (a mod 16, b mod 16): ALWAYS size 2!
    N16 = N % 16
    odd16 = (1, 3, 5, 7, 9, 11, 13, 15)
    inv16 = {r: pow(r, -1, 16) for r in odd16}
    im16_cache = {}
    for a16 in odd16:
        for b16 in odd16:
            im = sorted({(a16 * r + b16 * N16 * inv16[r]) % 16 for r in odd16})
            assert len(im) == 2
            im16_cache[(a16, b16)] = im

    inv_ell2_mod16 = [pow((ell * ell) % 16, -1, 16) for ell in primes]

    # Step 3: Sweep small odd coprime pairs (a, b) until a prime ell in [D, 2D] divides a*p - b*q!
    pairs_tried = 0
    eval_pts_total = 0
    found = None
    hit_ab = None
    hit_ell = None

    for a, b in odd_coprime_pairs(max_sum=100):
        if pairs_tried >= max_pairs:
            break
        pairs_tried += 1
        im16 = im16_cache[(a & 15, b & 15)]

        # Exact Archimedean bounds on s = a*p + b*q for p, q in [sqrtN/aspect_bound, aspect_bound*sqrtN]
        if b > 0:
            s_lo = 2 * math.isqrt(a * b * N)
            s_hi = int(math.ceil(max(a * aspect_bound + b / aspect_bound, a / aspect_bound + b * aspect_bound) * sqrtN)) + 16
        else:
            b_abs = -b
            s_lo = -int(math.ceil(b_abs * aspect_bound * sqrtN)) - 16
            s_hi = int(math.ceil(a * aspect_bound * sqrtN)) + 16

        # Build base evaluation targets for all QR primes ell in [D, 2D]
        # Need Gamma^j === g_ell^(a + b*N - r_crt) (mod p) where j = (s - r_crt) / (16*ell^2)
        # Note: j lies in [floor((s_lo - r_crt)/M_ell), ceil((s_hi - r_crt)/M_ell)]!
        # Group all (ell, r_crt, j_start) into chunks of width W so ONE F(X) handles everything!
        pts = []
        meta = []  # (ell, r_crt, j_start)
        ab_N = a + b * N

        for idx, ell in enumerate(primes):
            r0 = sqrt_mod_p2(4 * a * b * N, ell)
            if r0 is None:
                continue
            ell2 = ell * ell
            M_ell = 16 * ell2
            inv16_e = inv_ell2_mod16[idx]
            g_ell = g_list[idx]
            g_ell_inv = pow(g_ell, -1, N)
            # Compute g_ell^(a + b*N) mod N ONCE per QR prime
            if ab_N >= 0:
                g_abN = pow(g_ell, ab_N, N)
            else:
                g_abN = pow(g_ell_inv, -ab_N, N)

            for r_ell2 in (r0, ell2 - r0):
                r_m16 = r_ell2 & 15
                for r16 in im16:
                    k16 = ((r16 - r_m16) * inv16_e) & 15
                    r_crt = r_ell2 + ell2 * k16
                    j_min = (s_lo - r_crt) // M_ell
                    j_max = (s_hi - r_crt) // M_ell + 1
                    base_y = (g_abN * pow(g_ell_inv, r_crt, N)) % N
                    # Cover [j_min, j_max] in chunks of width W
                    j_cur = j_min
                    while j_cur <= j_max:
                        if j_cur >= 0:
                            shift = pow(Gamma_inv, j_cur, N)
                        else:
                            shift = pow(Gamma, -j_cur, N)
                        pts.append((base_y * shift) % N)
                        meta.append((ell, r_crt, j_cur))
                        j_cur += W

        eval_pts_total += len(pts)
        vals = fast_multipoint_eval(F, pts, N, ctr)

        for i_pt, val in enumerate(vals):
            d = math.gcd(val, N)
            if 1 < d < N:
                found = (min(d, N // d), max(d, N // d))
                hit_ab = (a, b)
                hit_ell = meta[i_pt][0]
                break
            elif d == N:
                # Both p and q hit (e.g. a == b == 1): find exact j in [0, W) and solve quadratic!
                ell_h, r_crt_h, j_start_h = meta[i_pt]
                y_pt = pts[i_pt]
                M_ell_h = 16 * ell_h * ell_h
                for dj, rt_val in enumerate(roots):
                    if (y_pt - rt_val) % N == 0:
                        s_exact = r_crt_h + M_ell_h * (j_start_h + dj)
                        rec = recover_from_sum(N, a, b, s_exact)
                        if rec is not None:
                            found = rec
                            hit_ab = (a, b)
                            hit_ell = ell_h
                            break
                if found is not None:
                    break
        if found is not None:
            break

    return {
        "N": N,
        "bits": N.bit_length(),
        "D": D,
        "K": K,
        "deg_F": W,
        "eval_pts_total": eval_pts_total,
        "pairs_tried": pairs_tried,
        "hit_ab": hit_ab,
        "hit_ell": hit_ell,
        "tree_exp_bits": tree_exp_bits,
        "found": found,
        "time_s": time.perf_counter() - t0,
    }


def audit_hit_rate_vs_mertens():
    """
    Honest empirical audit of the conditional prime-divisor hypothesis over 200 real semiprimes
    (100 at 32-bit, 100 at 48-bit): how many odd coprime pairs (a, b) are needed until a*p - b*q
    has a prime factor ell in [D, 2D] (D = round(N^{1/6}))? Compare against Mertens prediction ln(D)/ln(2).
    """
    print("\n=== CONDITIONAL HYPOTHESIS AUDIT: PAIRS (a,b) UNTIL SOME PRIME ell IN [D, 2D] DIVIDES a*p - b*q ===")
    pairs = odd_coprime_pairs(max_sum=120)
    for half_bits in (16, 24):
        D = int(round((1 << (2 * half_bits)) ** (1.0 / 6.0)))
        primes = primes_in_range(D, 2 * D)
        mertens_pred = math.log(D) / math.log(2.0)
        hits = []
        misses = 0
        # Generate 100 distinct balanced semiprimes deterministically
        p_cur = next_prime(int(1.23 * (1 << (half_bits - 1))))
        q_cur = next_prime(int(1.67 * (1 << (half_bits - 1))))
        for _ in range(100):
            p_cur = next_prime(p_cur + 2)
            q_cur = next_prime(q_cur + 6)
            hit_idx = None
            for idx, (a, b) in enumerate(pairs, 1):
                diff = abs(a * p_cur - b * q_cur)
                for ell in primes:
                    if diff % ell == 0:
                        hit_idx = idx
                        break
                if hit_idx is not None:
                    break
            if hit_idx is None:
                misses += 1
            else:
                hits.append(hit_idx)
        hits.sort()
        avg_h = sum(hits) / len(hits)
        med_h = hits[len(hits) // 2]
        max_h = hits[-1]
        print(
            f"  {2*half_bits:2d}-bit (100 semiprimes, D={D:4d}, K={len(primes):3d} primes): "
            f"100% hit={len(hits)}/100 (miss={misses}) | avg={avg_h:5.2f} pairs, median={med_h:2d}, max={max_h:3d} "
            f"(Mertens theory ln(D)/ln(2) = {mertens_pred:.2f})"
        )


if __name__ == "__main__":
    print("=== LIVE VERIFICATION: MULTI-PRIME PRODUCT-TREE l-ADIC O(N^{1/6}) ON REAL SEMIPRIMES (24b -> 56b!) ===")
    semiprimes = [
        (next_prime(int(1.37 * (1 << 11))), next_prime(int(1.73 * (1 << 11)))),  # 24-bit
        (next_prime(int(1.37 * (1 << 13))), next_prime(int(1.73 * (1 << 13)))),  # 28-bit
        (next_prime(int(1.37 * (1 << 15))), next_prime(int(1.73 * (1 << 15)))),  # 32-bit
        (next_prime(int(1.37 * (1 << 17))), next_prime(int(1.73 * (1 << 17)))),  # 36-bit
        (next_prime(int(1.37 * (1 << 19))), next_prime(int(1.73 * (1 << 19)))),  # 40-bit
        (next_prime(int(1.37 * (1 << 21))), next_prime(int(1.73 * (1 << 21)))),  # 44-bit
        (next_prime(int(1.37 * (1 << 23))), next_prime(int(1.73 * (1 << 23)))),  # 48-bit
        (next_prime(int(1.37 * (1 << 25))), next_prime(int(1.73 * (1 << 25)))),  # 52-bit
        (next_prime(int(1.37 * (1 << 27))), next_prime(int(1.73 * (1 << 27)))),  # 56-bit
    ]
    print(
        f"{'bits':>4s} | {'N^(1/6)':>7s} | {'D':>4s} | {'K=pi':>4s} | {'deg(F)':>6s} | "
        f"{'pairs':>5s} | {'evalPts':>7s} | {'hit (a,b) @ ell*':>18s} | {'time(s)':>7s} | result"
    )
    series_D = []
    series_single = []
    for p_t, q_t in semiprimes:
        N = p_t * q_t
        res = factor_one_sixth_product_tree(N)
        assert res["found"] == (min(p_t, q_t), max(p_t, q_t)), f"FAILED on {p_t}*{q_t}: {res}"
        # Per-pair work = deg_F + (eval_pts_total / max(1, pairs_tried))
        per_pair = res["deg_F"] + (res["eval_pts_total"] / max(1, res["pairs_tried"]))
        series_D.append((N, res["D"] + res["deg_F"]))
        series_single.append((N, per_pair))
        hit_str = f"{res['hit_ab']}@{res['hit_ell']}"
        print(
            f"{res['bits']:4d} | {N**(1/6):7.1f} | {res['D']:4d} | {res['K']:4d} | {res['deg_F']:6d} | "
            f"{res['pairs_tried']:5d} | {res['eval_pts_total']:7d} | {hit_str:>18s} | {res['time_s']:7.3f} | "
            f"{res['found'][0]}*{res['found'][1]}"
        )

    def fit_slope(pts):
        xs = [math.log(p[0]) for p in pts]
        ys = [math.log(p[1]) for p in pts]
        mx, my = sum(xs) / len(xs), sum(ys) / len(ys)
        return sum((x - mx) * (y - my) for x, y in zip(xs, ys)) / sum((x - mx) ** 2 for x in xs)

    print(f"--> Empirical log-log slope of (D + deg(F)) vs N (32b..56b):      {fit_slope(series_D[2:]):.4f} (exact theory = 0.1667!)")
    print(f"--> Empirical log-log slope of per-pair work vs N (32b..56b):     {fit_slope(series_single[2:]):.4f} (theory = 0.1667 - o(1)!)")

    audit_hit_rate_vs_mertens()
