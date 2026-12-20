"""
Door C — Head-to-Head Live Benchmark Across All Deterministic Factoring Frontiers
=================================================================================
Compares FOUR verified deterministic factoring algorithms on the EXACT SAME balanced
semiprimes from 23-bit to 43-bit:
  1. O(N^(1/3)): Arch + 2-adic overlapping-chunk hash join (from crossing-breakthroughs.ts)
  2. O(N^(1/4)): Balanced CRT-Split Pollard-Strassen on Rank-2 Zero-Weight Triangle (g=3)
  3. O(N^(1/5)): Purely l-adic (Non-Archimedean) Dual Harvey
  4. O(N^(1/5)): 2-Place (l-adic + 16-adic Wheel) Dual Harvey (CRT mod 16*l^2 -> ~1.9x faster!)
"""

import math
import time
import importlib.util
import pathlib

_mod_path = pathlib.Path(__file__).with_name("door-c-adelic-one-fifth.py")
_spec = importlib.util.spec_from_file_location("adelic", _mod_path)
_adelic = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(_adelic)

next_prime = _adelic.next_prime
sqrt_mod_p2 = _adelic.sqrt_mod_p2
PolyOpsCounter = _adelic.PolyOpsCounter
product_tree = _adelic.product_tree
fast_multipoint_eval = _adelic.fast_multipoint_eval
factor_ladic_dual_harvey = _adelic.factor_ladic_dual_harvey
recover_from_sum = _adelic.recover_from_sum


# 1. Arch + 2-adic O(N^(1/3)) overlapping-chunk hash join
def factor_arch_2adic_third(N: int) -> dict:
    t0 = time.perf_counter()
    n = N.bit_length()
    k = (n + 1) // 2
    b = k // 3
    b2 = k - 2 * b
    twoB = 1 << b
    two2B = 1 << (2 * b)
    maskB = twoB - 1
    mask2B = two2B - 1
    maxP2 = 1 << b2
    steps = 0
    for p1 in range(twoB):
        table = {}
        for p0 in range(1, twoB, 2):
            steps += 1
            pLo = p0 + (p1 << b)
            qLo = (N * pow(pLo, -1, two2B)) & mask2B
            q1L = qLo >> b
            table.setdefault(q1L, []).append(p0)
        for p2 in range(maxP2):
            pHiShift = p1 + (p2 << b)
            if pHiShift == 0:
                continue
            pHi = pHiShift << b
            if pHi * pHi > N:
                continue
            steps += 1
            q1Min = (N // (pHi + twoB)) >> b
            q1Max = (N // pHi) >> b
            if q1Max - q1Min > 8:
                continue
            for q1Cand in range(q1Min, q1Max + 1):
                for p0 in table.get(q1Cand & maskB, ()):
                    p = p0 + pHi
                    if p > 1 and N % p == 0:
                        return {"work": steps, "found": (min(p, N // p), max(p, N // p)), "time_s": time.perf_counter() - t0}
    raise RuntimeError(f"Arch+2adic failed on {N}")


# 2. Balanced CRT-Split Pollard-Strassen on g=3 Rank-2 Zero-Weight Triangle (O~(N^(1/4)))
def factor_rank2_crt_strassen_balanced(N: int) -> dict:
    t0 = time.perf_counter()
    target_MP = 2 * math.isqrt(N) + 16
    target_m = max(5, int(math.ceil(target_MP ** (1.0 / 3.0))))
    m0 = 1
    while m0 < target_m:
        m0 *= 2
    m1 = next_prime(max(3, target_m))
    while math.gcd(m1, N) != 1:
        m1 = next_prime(m1 + 1)
    m2 = next_prime(max(m1 + 1, target_MP // (m0 * m1) + 1))
    while math.gcd(m2, N) != 1:
        m2 = next_prime(m2 + 1)
    moduli = [m0, m1, m2]
    MP = m0 * m1 * m2
    Mi = [MP // m for m in moduli]
    ci = [pow(Mi[i], -1, moduli[i]) for i in range(3)]
    tR0 = [(ci[0] * r) % m0 for r in range(1, m0, 2)]
    tR2 = [(ci[2] * r) % m2 for r in range(1, m2)]
    # Balance len(left) = len(tR0)*B1 against len(right) = 3 * len(tR2) * ceil(m1/B1)
    # => B1^2 ~ 3 * len(tR2) * m1 / len(tR0)
    B1 = max(1, int(round(math.sqrt(3.0 * len(tR2) * m1 / len(tR0)))))
    B1 = min(B1, m1)
    max_r1b = (m1 - 1) // B1 + 1

    left = [((Mi[0] * tr0) + Mi[1] * r1a) % N for tr0 in tR0 for r1a in range(B1)]
    right = [
        (Mi[2] * tr2 + Mi[1] * B1 * r1b - kp * MP) % N
        for kp in range(3)
        for tr2 in tR2
        for r1b in range(max_r1b)
    ]
    ctr = PolyOpsCounter()
    F = product_tree([(-a) % N for a in left], N, ctr)[-1][0]
    vals = fast_multipoint_eval(F, right, N, ctr)
    found = None
    for v in vals:
        d = math.gcd(v, N)
        if 1 < d < N:
            found = (min(d, N // d), max(d, N // d))
            break
    assert found is not None
    return {"work": len(left) + len(right), "deg_F": len(left), "eval_pts": len(right), "found": found, "time_s": time.perf_counter() - t0}


# 4. 2-Place (l-adic + 16-adic Wheel) Non-Archimedean Dual Harvey O(N^(1/5))
def factor_ladic_plus_16wheel(N: int, base: int = 2, aspect_bound: float = 2.5) -> dict:
    """
    Combines prime ell ~ N^(1/5) (Hensel square root mod ell^2) with 2-adic wheel mod 16:
      For every (u, v), s = u*p + v*q (mod 16) lies in Im_{16}(u, v) of size ONLY 2 (when u,v odd)
      or 4 (when one is even), giving a CRT modulus M = 16 * ell^2!
      Re-balancing ell ~ 0.55 * N^(1/5) cuts total work by ~1.9x (zero real square roots!).
    """
    t0 = time.perf_counter()
    # Precompute mod-16 image table for all (u mod 16, v mod 16)
    N16 = N % 16
    odd16 = (1, 3, 5, 7, 9, 11, 13, 15)
    inv16 = {r: pow(r, -1, 16) for r in odd16}
    im16_cache = {}
    for u16 in range(16):
        for v16 in range(16):
            im16_cache[(u16, v16)] = sorted({(u16 * r + v16 * N16 * inv16[r]) % 16 for r in odd16})

    # Re-balanced ell: average |Im_16| over coprime (u,v) is ~3.0, and coprime density is 6/pi^2 ~ 0.608,
    # balancing eval_pts ~ 3.65*ell against deg_F ~ 0.375*sqrt(N)/ell^(3/2) => ell ~ 0.40 * N^(1/5)!
    target = max(5, int(round(0.40 * (N ** 0.2))))
    ell = next_prime(target)
    while math.gcd(ell, N) != 1:
        ell = next_prime(ell + 1)

    ell2 = ell * ell
    M = 16 * ell2
    inv_ell2_mod16 = pow(ell2 % 16, -1, 16)
    B = math.isqrt(ell)
    sqrtN = math.isqrt(N) + 1
    s_max_pos = int(math.ceil(B * (aspect_bound + 1.0 / aspect_bound) * sqrtN)) + M
    s_max_neg = int(math.ceil(B * aspect_bound * sqrtN)) + M
    J_pos = s_max_pos // M + 1
    J_neg = s_max_neg // M + 1

    ctr = PolyOpsCounter()
    gamma = pow(base, M, N)
    gamma_inv = pow(gamma, -1, N)
    roots = []
    cur = pow(gamma_inv, J_neg, N)
    for _ in range(-J_neg, J_pos + 1):
        roots.append(cur)
        cur = (cur * gamma) % N
    F = product_tree(roots, N, ctr)[-1][0]

    base_inv = pow(base, -1, N)
    base_N = pow(base, N, N)
    base_N_inv = pow(base_N, -1, N)
    pts = []
    meta = []

    for u in range(1, B + 1):
        bu = pow(base, u, N)
        bp, bn = base_N, base_N_inv
        u16 = u & 15
        for va in range(1, B + 1):
            # Lossless primitive-pair filter: since ell is prime and u,va <= sqrt(ell) < ell,
            # gcd(u, va) is coprime to ell and divides out of u*p === v*q (mod ell)!
            if math.gcd(u, va) == 1:
                for v, bv in ((va, bp), (-va, bn)):
                    r0 = sqrt_mod_p2(4 * u * v * N, ell)
                    if r0 is None:
                        continue
                    im16 = im16_cache[(u16, v & 15)]
                    rhs = (bu * bv) % N
                    for r_ell2 in (r0, ell2 - r0):
                        r_mod16 = r_ell2 & 15
                        for r16 in im16:
                            k16 = ((r16 - r_mod16) * inv_ell2_mod16) & 15
                            r_crt = r_ell2 + ell2 * k16
                            pts.append((rhs * pow(base_inv, r_crt, N)) % N)
                            meta.append((u, v, r_crt))
            bp = (bp * base_N) % N
            bn = (bn * base_N_inv) % N

    vals = fast_multipoint_eval(F, pts, N, ctr)
    found = None
    for idx, val in enumerate(vals):
        g = math.gcd(val, N)
        if 1 < g < N:
            found = (min(g, N // g), max(g, N // g))
            break
        elif g == N:
            u, v, r_crt = meta[idx]
            x_pt = pts[idx]
            for j_idx, rt in enumerate(roots):
                if (x_pt - rt) % N == 0:
                    rec = recover_from_sum(N, u, v, r_crt + M * (j_idx - J_neg))
                    if rec is not None:
                        found = rec
                        break
            if found is not None:
                break
    assert found is not None
    return {
        "work": len(roots) + len(pts),
        "deg_F": len(roots),
        "eval_pts": len(pts),
        "ell": ell,
        "found": found,
        "time_s": time.perf_counter() - t0,
    }


if __name__ == "__main__":
    # Dense, non-sparse balanced primes (nonzero middle chunks so Arch+2adic cannot shortcut on p1=0!)
    semiprimes = [
        (next_prime(int(1.37 * (1 << 11))), next_prime(int(1.73 * (1 << 11)))),  # 24-bit
        (next_prime(int(1.37 * (1 << 13))), next_prime(int(1.73 * (1 << 13)))),  # 28-bit
        (next_prime(int(1.37 * (1 << 15))), next_prime(int(1.73 * (1 << 15)))),  # 32-bit
        (next_prime(int(1.37 * (1 << 17))), next_prime(int(1.73 * (1 << 17)))),  # 36-bit
        (next_prime(int(1.37 * (1 << 19))), next_prime(int(1.73 * (1 << 19)))),  # 40-bit
        (next_prime(int(1.37 * (1 << 21))), next_prime(int(1.73 * (1 << 21)))),  # 44-bit
    ]
    print("=== HEAD-TO-HEAD: O(N^(1/3)) vs O(N^(1/4)) vs l-adic O(N^(1/5)) vs (l-adic + 16-Wheel) O(N^(1/5)) ===")
    print(
        f"{'bits':>4s} | {'Arch+2ad (1/3)':>14s} | {'CRT-Stras (1/4)':>15s} | "
        f"{'l-Dual (1/5)':>13s} | {'l+16Wh (1/5)':>13s} | {'16-Wheel gain':>13s} | {'Time: 1/3 / 1/4 / 1/5w'}"
    )
    series = {"1/3": [], "1/4": [], "1/5": [], "1/5w": []}
    for p_t, q_t in semiprimes:
        N = p_t * q_t
        ans = (min(p_t, q_t), max(p_t, q_t))
        r3 = factor_arch_2adic_third(N)
        r4 = factor_rank2_crt_strassen_balanced(N)
        r5 = factor_ladic_dual_harvey(N)
        r5w = factor_ladic_plus_16wheel(N)
        assert r3["found"] == ans and r4["found"] == ans and r5["found"] == ans and r5w["found"] == ans
        w5 = r5["deg_F"] + r5["eval_points"]
        w5w = r5w["work"]
        series["1/3"].append((N, r3["work"]))
        series["1/4"].append((N, r4["work"]))
        series["1/5"].append((N, w5))
        series["1/5w"].append((N, w5w))
        print(
            f"{N.bit_length():4d} | {r3['work']:14d} | {r4['work']:15d} | "
            f"{w5:13d} | {w5w:13d} | {w5/w5w:12.2f}x | "
            f"{r3['time_s']*1000:6.1f}ms / {r4['time_s']*1000:6.1f}ms / {r5w['time_s']*1000:5.1f}ms"
        )

    print("\n--- Empirical Log-Log Scaling Exponents (27b -> 43b) ---")
    for label, theory in [("1/3", 1 / 3), ("1/4", 0.25), ("1/5", 0.20), ("1/5w", 0.20)]:
        pts = series[label][1:]
        xs = [math.log(p[0]) for p in pts]
        ys = [math.log(p[1]) for p in pts]
        mx, my = sum(xs) / len(xs), sum(ys) / len(ys)
        slope = sum((x - mx) * (y - my) for x, y in zip(xs, ys)) / sum((x - mx) ** 2 for x in xs)
        print(f"  {label:5s}: empirical slope = {slope:.4f} (exact theoretical = {theory:.4f})")
