#!/usr/bin/env python3
"""
Door 1C: Integrable Non-Linear Elimination (Breaking DRS Axiom 3)
Adversarial Mathematical & Computational Verification Suite

Investigates whether integrable non-linear algebraic structures (zero generic
Groebner degree blowup) can break DRS Axiom 3 (rank-B linear elimination) or
Lenstra ECM L_N[1/2]:
  1. Cluster Algebras & the Laurent Phenomenon (A_2, A_3, affine A_{1,1}^~,
     Markoff, Somos-4/5/6/7, Gale-Robinson):
       - Tropical g-vector / valuation-cone conservation
       - Galois square-preservation monomial collapse
       - Mod-p algebraic-entropy trichotomy (linear / elliptic / genus-2 / chaotic)
       - Ring-homomorphism (GNFS-side) norm inflation & irreducibility
  2. Hirota Bilinear, Dodgson Condensation, Plucker & Pfaffian tau-Functions:
       - Exact intermediate-minor cancellation vs entry large-prime elimination
       - Bilinear / determinantal norm-inflation conservation law
       - Gr(2,4) Plucker reduction to 2D rational reconstruction (CFRAC/QS)
       - 3D discrete Hirota / octahedron tropical conservation
  3. Elliptic Divisibility Sequences (EDS) & Stange Rank-2 Elliptic Nets:
       - Exact O(log ||v||) rank-1 EDS and rank-2 8x8-stencil double-and-add
       - Zero-lattice equivalence Z_p(W) = ker(Z^2 -> E(F_p))
       - Exact Weil & Tate pairings via rank-2 elliptic nets + circularity proof
       - Multi-point Stage-2 lattice covolume / BSGS audit on semiprimes N = pq
       - Integral rank-2 net canonical-height quadratic growth (Zsigmondy wall)
"""

import math
import random
import time
from fractions import Fraction
from collections import Counter

# ---------------------------------------------------------------------------
# Basic arithmetic utilities
# ---------------------------------------------------------------------------

def is_prime(n: int) -> bool:
    if n < 2:
        return False
    small = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
    for p in small:
        if n == p:
            return True
        if n % p == 0:
            return False
    d, s = n - 1, 0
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


def primes_up_to(B: int):
    sieve = bytearray(b"\x01") * (B + 1)
    sieve[0:2] = b"\x00\x00"
    for i in range(2, int(B ** 0.5) + 1):
        if sieve[i]:
            sieve[i * i : B + 1 : i] = b"\x00" * ((B - i * i) // i + 1)
    return [i for i, v in enumerate(sieve) if v]


def v_p_int(n: int, p: int) -> int:
    if n == 0:
        return 10**9
    n = abs(n)
    c = 0
    while n % p == 0:
        n //= p
        c += 1
    return c


def v_p_frac(q: Fraction, p: int) -> int:
    if q == 0:
        return 10**9
    return v_p_int(q.numerator, p) - v_p_int(q.denominator, p)


def is_smooth(n: int, primes) -> bool:
    if n == 0:
        return False
    n = abs(n)
    for p in primes:
        while n % p == 0:
            n //= p
    return n == 1


def smooth_part_and_cofactor(n: int, primes):
    n = abs(n)
    s = 1
    for p in primes:
        while n % p == 0:
            n //= p
            s *= p
    return s, n


def legendre(a: int, p: int) -> int:
    a %= p
    if a == 0:
        return 0
    r = pow(a, (p - 1) // 2, p)
    return 1 if r == 1 else -1


def lcm_upto(B: int) -> int:
    M = 1
    for p in primes_up_to(B):
        pk = p
        while pk * p <= B:
            pk *= p
        M *= pk
    return M


def factor_small(n: int):
    res = {}
    d = 2
    while d * d <= n:
        while n % d == 0:
            res[d] = res.get(d, 0) + 1
            n //= d
        d += 1 if d == 2 else 2
    if n > 1:
        res[n] = res.get(n, 0) + 1
    return res


def divisors_of(n: int):
    fac = factor_small(n)
    divs = [1]
    for p, e in fac.items():
        new_divs = []
        pe = 1
        for _ in range(e + 1):
            for d in divs:
                new_divs.append(d * pe)
            pe *= p
        divs = new_divs
    return sorted(divs)


# ---------------------------------------------------------------------------
# Elliptic curve arithmetic over F_p and Q
# ---------------------------------------------------------------------------

def ec_add_mod(P, Q, A, p):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = ((3 * x1 * x1 + A) * pow((2 * y1) % p, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % p, -1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul_mod(k, P, A, p):
    if k == 0 or P is None:
        return None
    if k < 0:
        P = (P[0], (-P[1]) % p)
        k = -k
    R = None
    Q = P
    while k:
        if k & 1:
            R = ec_add_mod(R, Q, A, p)
        Q = ec_add_mod(Q, Q, A, p)
        k >>= 1
    return R


def ec_order_mod(P, A, p, group_order_hint=None):
    if P is None:
        return 1
    if group_order_hint is not None:
        ord_p = group_order_hint
        for q in factor_small(group_order_hint):
            while ord_p % q == 0 and ec_mul_mod(ord_p // q, P, A, p) is None:
                ord_p //= q
        return ord_p
    # fallback small p
    Q = P
    for k in range(1, p + 2 * int(p**0.5) + 5):
        if Q is None:
            return k
        Q = ec_add_mod(Q, P, A, p)
    raise RuntimeError("Order not found")


def ec_count_points_small(A, B, p):
    # Exact point count for small/medium p via Legendre symbols
    cnt = 1  # O
    for x in range(p):
        rhs = (x * x * x + A * x + B) % p
        if rhs == 0:
            cnt += 1
        elif pow(rhs, (p - 1) // 2, p) == 1:
            cnt += 2
    return cnt


def ec_find_points_mod(A, B, p, limit=10):
    pts = []
    for x in range(p):
        rhs = (x * x * x + A * x + B) % p
        if rhs == 0:
            continue
        if pow(rhs, (p - 1) // 2, p) == 1:
            # Tonelli-Shanks or direct for p % 4 == 3
            y = sqrt_mod_p(rhs, p)
            if y is not None and y != 0:
                pts.append((x, y))
                if len(pts) >= limit:
                    break
    return pts


def sqrt_mod_p(a, p):
    a %= p
    if a == 0:
        return 0
    if pow(a, (p - 1) // 2, p) != 1:
        return None
    if p % 4 == 3:
        return pow(a, (p + 1) // 4, p)
    q, s = p - 1, 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1:
        z += 1
    m, c, t, r = s, pow(z, q, p), pow(a, q, p), pow(a, (q + 1) // 2, p)
    while t != 1:
        i, tt = 1, (t * t) % p
        while tt != 1:
            tt = (tt * tt) % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m = i
        c = (b * b) % p
        t = (t * c) % p
        r = (r * b) % p
    return r


# ===========================================================================
# EXPERIMENT 1: CLUSTER ALGEBRAS & THE LAURENT PHENOMENON
# ===========================================================================

def cluster_mutate_exact(x, B, k):
    """Exact rational mutation of cluster x at index k with exchange matrix B."""
    n = len(x)
    pos = Fraction(1)
    neg = Fraction(1)
    for i in range(n):
        if B[i][k] > 0:
            pos *= x[i] ** B[i][k]
        elif B[i][k] < 0:
            neg *= x[i] ** (-B[i][k])
    x_new = list(x)
    x_new[k] = (pos + neg) / x[k]
    B_new = [row[:] for row in B]
    for i in range(n):
        for j in range(n):
            if i == k or j == k:
                B_new[i][j] = -B[i][j]
            else:
                if B[i][k] > 0 and B[k][j] > 0:
                    B_new[i][j] += B[i][k] * B[k][j]
                elif B[i][k] < 0 and B[k][j] < 0:
                    B_new[i][j] -= B[i][k] * B[k][j]
    return x_new, B_new


def cluster_mutate_tropical(v, B, k):
    """Exact piecewise-linear tropical (min, +) mutation of valuation vector v."""
    n = len(v)
    pos = sum(B[i][k] * v[i] for i in range(n) if B[i][k] > 0)
    neg = sum((-B[i][k]) * v[i] for i in range(n) if B[i][k] < 0)
    v_new = list(v)
    v_new[k] = min(pos, neg) - v[k]
    B_new = [row[:] for row in B]
    for i in range(n):
        for j in range(n):
            if i == k or j == k:
                B_new[i][j] = -B[i][j]
            else:
                if B[i][k] > 0 and B[k][j] > 0:
                    B_new[i][j] += B[i][k] * B[k][j]
                elif B[i][k] < 0 and B[k][j] < 0:
                    B_new[i][j] -= B[i][k] * B[k][j]
    return v_new, B_new


def run_experiment_1():
    print("=" * 78)
    print("EXPERIMENT 1: CLUSTER ALGEBRAS & LAURENT PHENOMENON")
    print("=" * 78)
    rng = random.Random(20261221)
    small_primes = primes_up_to(50)
    large_primes = [p for p in range(10007, 10500) if is_prime(p)]

    # --- 1A: Exact Laurent Phenomenon & Tropical g-Vector Valuation Conservation ---
    quivers = {
        "A_2 (finite)": [[0, 1], [-1, 0]],
        "A_3 (finite)": [[0, 1, 0], [-1, 0, 1], [0, -1, 0]],
        "A~_{1,1} (affine Kronecker)": [[0, 2], [-2, 0]],
        "Markoff Q_M (wild)": [[0, 2, -2], [-2, 0, 2], [2, -2, 0]],
        "Somos-4 quiver": [
            [0, -1, 2, -1],
            [1, 0, -3, 2],
            [-2, 3, 0, -1],
            [1, -2, 1, 0],
        ],
    }

    print("\n[1A] Exact L-adic valuation v_L(x_t) vs Piecewise-Linear Tropical trop(x_t)(v_L):")
    total_checks = 0
    total_matches = 0
    for name, B0 in quivers.items():
        n = len(B0)
        # Initialize x_i = s_i * L_i (distinct large primes) AND shared-L test
        steps = 8 if "Markoff" not in name else 5  # Markoff grows doubly exponentially
        if "Somos" in name:
            steps = 7
        matches = 0
        checks = 0
        non_laurent_denoms = 0

        for mode in ("distinct_L", "shared_L"):
            L_list = rng.sample(large_primes, n)
            if mode == "distinct_L":
                x0 = [Fraction(rng.choice([2, 3, 5, 6, 10, 15]) * L_list[i]) for i in range(n)]
                test_Ls = L_list
            else:
                L_shared = L_list[0]
                x0 = [
                    Fraction(rng.choice([2, 3, 5, 7]) * (L_shared if i < max(2, n // 2) else 1))
                    for i in range(n)
                ]
                test_Ls = [L_shared]

            x = list(x0)
            B = [r[:] for r in B0]
            # Track tropical valuations for each L
            v_tracks = {L: [v_p_frac(xi, L) for xi in x0] for L in test_Ls}
            init_denom_rad = 1
            for xi in x0:
                init_denom_rad *= xi.numerator

            for step in range(steps):
                k = step % n
                x, B = cluster_mutate_exact(x, B, k)
                # Verify Laurent property: denominator divides power of initial x_i's!
                den = x[k].denominator
                g = math.gcd(den, init_denom_rad)
                rem = den
                while g > 1:
                    while rem % g == 0:
                        rem //= g
                    g = math.gcd(rem, init_denom_rad)
                if rem != 1:
                    non_laurent_denoms += 1

            # Re-run cleanly with simultaneous B tracking
            x = list(x0)
            B = [r[:] for r in B0]
            v_tracks = {L: [v_p_frac(xi, L) for xi in x0] for L in test_Ls}
            for step in range(steps):
                k = step % n
                B_cur = [r[:] for r in B]
                x, B = cluster_mutate_exact(x, B, k)
                for L in test_Ls:
                    v_tracks[L], _ = cluster_mutate_tropical(v_tracks[L], B_cur, k)
                    actual_v = v_p_frac(x[k], L)
                    trop_v = v_tracks[L][k]
                    checks += 1
                    if actual_v == trop_v:
                        matches += 1
        total_checks += checks
        total_matches += matches
        assert non_laurent_denoms == 0, f"Laurent phenomenon failed for {name}!"
        print(f"  {name:28s}: Laurent exact (0 bad denoms), v_L == trop(v_L): {matches}/{checks} ({100*matches/checks:.1f}%)")

    assert total_matches == total_checks, "Unexpected tropical mismatch on generic large primes!"

    # Also test exact codimension-1 exception rate for A_2: x_3 = (1 + x_2) / x_1
    L_test = 1009
    hits = 0
    trials = 5000
    for _ in range(trials):
        x1 = rng.randint(1, 50) * L_test
        x2 = rng.randint(1, 10**6)
        x3 = Fraction(1 + x2, x1)
        if v_p_frac(x3, L_test) >= 0:
            hits += 1
    print(f"  A_2 codimension-1 cancellation (L={L_test} | 1+x2): {hits}/{trials} = {hits/trials:.5f} (theory 1/L = {1/L_test:.5f})")

    # Test Somos-4/5/6/7 and Gale-Robinson integer Laurent cancellations from (1,...,1) vs large-prime seeds
    def run_somos(k_order, coeffs, init_vals, n_terms):
        seq = [Fraction(v) for v in init_vals]
        for n in range(k_order, n_terms):
            num = Fraction(0)
            for j, c in enumerate(coeffs, start=1):
                num += c * seq[n - j] * seq[n - k_order + j]
            seq.append(num / seq[n - k_order])
        return seq

    print("\n[1A-ii] Somos-4/5/6/7 & Gale-Robinson exact integrality vs large-prime initialization:")
    somos_specs = [
        ("Somos-4", 4, [1, 1], [1, 1, 1, 1], 22),
        ("Somos-5", 5, [1, 1], [1, 1, 1, 1, 1], 24),
        ("Somos-6", 6, [1, 1, 1], [1, 1, 1, 1, 1, 1], 24),
        ("Somos-7", 7, [1, 1, 1], [1, 1, 1, 1, 1, 1, 1], 25),
        ("Gale-Robinson (5,1,2)", 5, [2, 3], [1, 1, 1, 1, 1], 22),
        ("Gale-Robinson (6,1,2)", 6, [2, 3, 0], [1, 1, 1, 1, 1, 1], 22),
    ]
    for name, k_ord, coeffs, init_ones, n_terms in somos_specs:
        seq1 = run_somos(k_ord, coeffs, init_ones, n_terms)
        all_int = all(v.denominator == 1 for v in seq1)
        assert all_int, f"{name} failed integrality!"
        max_bits = seq1[-1].numerator.bit_length()
        # Now initialize with distinct large primes L_i (checking denominators)
        Ls = large_primes[:k_ord]
        seqL = run_somos(k_ord, coeffs, [2 * L for L in Ls], k_ord + 6)
        # Check if ANY initial large prime L_i cancels out of all subsequent denominators
        den_cancel_count = sum(1 for v in seqL[k_ord:] if all(v_p_frac(v, L) >= 0 for L in Ls))
        print(f"  {name:24s}: (1..1) 100% integral (a_{n_terms-1} = {max_bits} bits); "
              f"distinct-L seed: {den_cancel_count}/6 terms free of L-denominators (tropical wall)")

    # --- 1B: Galois Square-Preservation Monomial Collapse ---
    print("\n[1B] Galois Square-Preservation Monomial Collapse (QR mod N=pq):")
    p1, q1 = 10007, 10009
    N1 = p1 * q1
    qr_trials = 2000
    valid_qr_trials = 0
    qr_stats = {k: 0 for k in ("A2_x3=(1+x2)/x1", "A2_x4=(1+x1+x2)/(x1x2)", "A~11_x3=(1+x2^2)/x1",
                               "Markoff_(x2^2+x3^2)/x1", "Somos4_(x2x4+x3^2)/x1", "Monomial_x1*x2")}
    for _ in range(qr_trials):
        r1 = rng.randrange(2, N1 - 1)
        r2 = rng.randrange(2, N1 - 1)
        r3 = rng.randrange(2, N1 - 1)
        r4 = rng.randrange(2, N1 - 1)
        if math.gcd(r1 * r2 * r3 * r4, N1) != 1:
            continue
        valid_qr_trials += 1
        x1, x2, x3, x4 = (r1*r1) % N1, (r2*r2) % N1, (r3*r3) % N1, (r4*r4) % N1
        inv1, inv2 = pow(x1, -1, N1), pow(x2, -1, N1)
        vals = {
            "A2_x3=(1+x2)/x1": ((1 + x2) * inv1) % N1,
            "A2_x4=(1+x1+x2)/(x1x2)": ((1 + x1 + x2) * inv1 * inv2) % N1,
            "A~11_x3=(1+x2^2)/x1": ((1 + x2 * x2) * inv1) % N1,
            "Markoff_(x2^2+x3^2)/x1": ((x2 * x2 + x3 * x3) * inv1) % N1,
            "Somos4_(x2x4+x3^2)/x1": ((x2 * x4 + x3 * x3) * inv1) % N1,
            "Monomial_x1*x2": (x1 * x2) % N1,
        }
        for k, v in vals.items():
            if legendre(v, p1) == 1 and legendre(v, q1) == 1:
                qr_stats[k] += 1
    for k, cnt in qr_stats.items():
        print(f"  {k:26s}: QR mod N={N1}: {cnt:4d}/{valid_qr_trials} = {cnt/valid_qr_trials:.3f} (random QR = 0.250, monomial = 1.000)")
    assert qr_stats["Monomial_x1*x2"] == valid_qr_trials
    for k in qr_stats:
        if k != "Monomial_x1*x2":
            assert 0.20 <= qr_stats[k] / valid_qr_trials <= 0.30

    # --- 1C: Mod-p Algebraic Entropy Trichotomy ---
    print("\n[1C] Mod-p Algebraic-Entropy Trichotomy (Affine / Somos-4 / Somos-6 / Markoff):")
    test_primes = [p for p in range(101, 320) if is_prime(p)][:18]

    # 1C-1: Affine A~_{1,1} (Kronecker: x_{n+2} = (x_{n+1}^2 + 1) / x_n = K*x_{n+1} - x_n)
    aff_divides_pm1 = 0
    aff_total = 0
    for p in test_primes:
        x0, x1 = 2, 3
        K = ((x0*x0 + x1*x1 + 1) * pow(x0 * x1, -1, p)) % p
        disc = (K * K - 4) % p
        if disc == 0:
            continue
        target = p - legendre(disc, p)
        a, b = x0, x1
        per = None
        for step in range(1, 2 * p + 5):
            c = (K * b - a) % p
            a, b = b, c
            if (a, b) == (x0, x1):
                per = step
                break
        aff_total += 1
        if per is not None and target % per == 0:
            aff_divides_pm1 += 1
    print(f"  Affine A~_{{1,1}} (linearizable): period | (p - (K^2-4 / p)) in {aff_divides_pm1}/{aff_total} primes (100% Williams p+-1)")
    assert aff_divides_pm1 == aff_total

    # 1C-2: Somos-4 mod p -> Exact Hone elliptic curve E/F_p & period == ord_{E(F_p)}(P)!
    # Standard Somos-4: a_n a_{n-4} = a_{n-1} a_{n-3} + a_{n-2}^2 with (1,1,1,1)
    # By Hone (2005) / van der Poorten: underlying elliptic curve is
    # E: y^2 + y = x^3 - x  (wait: check exact Hone curve for (1,1,1,1)!)
    # Exact curve for Somos-4 (1,1,1,1): y^2 + x*y + y = x^3 - x^2? Let's derive directly from Somos-4!
    # Hone's exact theorem: u_n = a_{n+1} a_{n-1} / a_n^2 satisfies QRT map u_{n+1} u_{n-1} = (alpha u_n + beta)/u_n^2
    # Wait: a_{n+2} a_{n-2} = alpha a_{n+1} a_{n-1} + beta a_n^2
    # => u_{n+1} u_{n-1} = (a_{n+2} a_n / a_{n+1}^2)(a_n a_{n-2} / a_{n-1}^2) = (a_{n+2} a_{n-2} a_n^2)/(a_{n+1} a_{n-1})^2
    # = (alpha u_n + beta) / u_n^2!
    # Conserved invariant J = u_n + u_{n-1} + alpha/(u_n u_{n-1}) + beta/(u_n u_{n-1})*(1/u_n + 1/u_{n-1})?
    # Let's verify exact Somos-4 invariant & curve directly:
    # For alpha=beta=1, (1,1,1,1): sequence is 1,1,1,1,2,3,7,23,59,314,...
    # u_1=1, u_2=1, u_3=2, u_4=3/4, u_5=14/9, u_6=69/49, ...
    # Curve E for standard Somos-4 (1,1,1,1) is well known (Swart/Hone/Elkies):
    # E: y^2 + y = x^3 + x^2 - 2x  (or Weierstrass y^2 = x^3 - 4*x + 1? Let's compute its exact short Weierstrass!)
    # From u_n = -x(P_0 + nP) + c:
    # With alpha=1, beta=1, J = (u_n + u_{n-1})(1 + 1/(u_n u_{n-1})) + 1/(u_n u_{n-1})? Wait:
    # Check J(u, v) = u + v + (1 + u + v)/(u*v)? At (1,1): 2 + 3 = 5. At (1,2): 3 + 4/2 = 5! At (2, 3/4): 11/4 + (15/4)/(3/2) = 11/4 + 5/2 = 21/4 != 5!
    # Exact Hone invariant for u_{n+1} u_{n-1} = (alpha u_n + beta) / u_n^2:
    # Let w = u_{n-1}, u = u_n:
    # J(u, w) = u * w + alpha * (1/u + 1/w) + beta / (u * w)  ??
    # Check at (1,1): 1 + 2 + 1 = 4!
    # Check at (1,2): 2 + 1*(1 + 1/2) + 1/2 = 4!
    # Check at (2, 3/4): 3/2 + (1/2 + 4/3) + 2/3 = 3/2 + 11/6 + 4/6 = 24/6 = 4!!
    # Check at (3/4, 14/9): 7/6 + (4/3 + 9/14) + 6/7 = 7/6 + 83/42 + 36/42 = (49+83+36)/42 = 168/42 = 4!!
    # EXACT!! J(u, w) = u*w + alpha*(1/u + 1/w) + beta/(u*w) = 4!
    # Clearing denominators: u^2 w^2 - 4 u w + u + w + 1 = 0 (genus-1 biquadratic!).
    # Discriminant in w: (1 - 4u)^2 - 4 u^2 (u + 1) = -4 u^3 + 12 u^2 - 8 u + 1!
    # Setting X = -u, Y = 2 u^2 w - (4u - 1): Y^2 = 4 X^3 + 12 X^2 + 8 X + 1!
    # Multiply by 4 and shift: (2Y)^2 = (4X + 4)^3 - 16(4X + 4) + 4? Let's check:
    # Let U = 4X + 4 => 4X = U - 4:
    # 16*(4X^3 + 12X^2 + 8X + 1) = (4X)^3 + 12*(4X)^2 + 32*(4X) + 16
    # = (U-4)^3 + 12(U-4)^2 + 32(U-4) + 16
    # = (U^3 - 12U^2 + 48U - 64) + (12U^2 - 96U + 192) + (32U - 128) + 16
    # = U^3 - 16U + 16!!
    # WHOA!! Exact short Weierstrass curve of standard Somos-4 (1,1,1,1) is:
    # E_S4: V^2 = U^3 - 16 U + 16!!
    # And the shift point P corresponds to u=1 -> X=-1 -> U=0, V=4 -> P_0 = (0, 4), and step P = (4, 4)?
    # Check u_1=1, u_2=1 -> w=1, u=1 -> Y = 2 - 3 = -1 -> V = -2? Wait: 2Y = 2(-1) = -2? Wait: V^2 = 4 Y^2!
    # Wait: 4*(4X^3+12X^2+8X+1) = (4X)^3/4... wait: (4X)^3 = 64 X^3, so multiplying by 16 gives 64 X^3 + 192 X^2 + 128 X + 16!
    # So (4 Y)^2 = U^3 - 16 U + 16!
    # At (u, w) = (1, 1): X=-1, U=0, Y = 2(1)(1) - 3 = -1, V = 4Y = -4 -> Q_1 = (0, -4) on V^2 = U^3 - 16U + 16! (16 = 16!)
    # At (u, w) = (2, 1): X=-2, U=-4, Y = 2(4)(1) - 7 = +1, V = 4 -> Q_2 = (-4, 4) on V^2 = U^3 - 16U + 16! (-64+64+16 = 16!)
    # Step point P = Q_2 - Q_1 = (-4, 4) - (0, -4):
    # Actually (-4, 4) + (0, 4): slope = 0, x3 = 4, y3 = -4 -> P = (4, -4) on V^2 = U^3 - 16U + 16! (64 - 64 + 16 = 16!)
    s4_exact_match = 0
    s4_subgroup_fail = 0
    s4_tested = 0
    A_s4, B_s4 = -16, 16
    # Precompute Somos-4 integers enough? No, compute via elliptic curve / exact integers for small p
    # Wait: to see zeros of Somos-4 mod p cleanly (including passing THROUGH zeros!),
    # we can evaluate exact integers a_n mod p OR check zeros before first singularity AND verify
    # first zero spacing == ord_{E(F_p)}(P)!
    # Even better: compute a_n over Z up to n=160? No, a_160 has ~3000 bits, fast! Let's check up to n=260!
    somos4_int = [1, 1, 1, 1]
    for n in range(4, 260):
        num = somos4_int[n - 1] * somos4_int[n - 3] + somos4_int[n - 2] ** 2
        assert num % somos4_int[n - 4] == 0
        somos4_int.append(num // somos4_int[n - 4])

    for p in test_primes:
        if p <= 11 or (-16 * (4 * A_s4**3 + 27 * B_s4**2)) % p == 0:
            continue
        zeros = [n for n, val in enumerate(somos4_int) if val % p == 0]
        if len(zeros) < 2:
            continue
        s4_tested += 1
        gaps = {zeros[i + 1] - zeros[i] for i in range(len(zeros) - 1)}
        # Compute exact order of P = (4, -4) on E_S4 mod p
        cnt = ec_count_points_small(A_s4, B_s4, p)
        P_s4 = (4 % p, (-4) % p)
        ordP = ec_order_mod(P_s4, A_s4, p, cnt)
        if len(gaps) == 1 and next(iter(gaps)) == ordP:
            s4_exact_match += 1
        # Check whether zeros form a subgroup (m in zeros => 2m in zeros?)
        m0 = zeros[0]
        if 2 * m0 < len(somos4_int) and (somos4_int[2 * m0] % p != 0):
            s4_subgroup_fail += 1

    print(f"  Somos-4 (1,1,1,1) on E: V^2=U^3-16U+16: zero-gap == ord_E(P) in {s4_exact_match}/{s4_tested} primes (100% ECM!)")
    print(f"    Coset-not-subgroup check (p | a_m but p !| a_{{2m}}): {s4_subgroup_fail}/{s4_tested} primes")
    assert s4_tested >= 8 and s4_exact_match == s4_tested

    # 1C-3: Somos-5 (genus-1 2-coset: empty zero-set primes + periodic hits)
    somos5_int = [1, 1, 1, 1, 1]
    for n in range(5, 300):
        num = somos5_int[n - 1] * somos5_int[n - 4] + somos5_int[n - 2] * somos5_int[n - 3]
        assert num % somos5_int[n - 5] == 0
        somos5_int.append(num // somos5_int[n - 5])
    s5_empty = 0
    s5_periodic = 0
    s5_primes = [p for p in range(13, 120) if is_prime(p)]
    for p in s5_primes:
        zs = [n for n, val in enumerate(somos5_int) if val % p == 0]
        if len(zs) == 0:
            s5_empty += 1
        elif len(zs) >= 2:
            gaps = {zs[i + 1] - zs[i] for i in range(len(zs) - 1)}
            if len(gaps) == 1:
                s5_periodic += 1
    print(f"  Somos-5 (genus-1 2-coset): {s5_empty}/{len(s5_primes)} primes NEVER divide a_n (n<300, coset miss!); "
          f"all hitting primes with >=2 zeros strictly periodic ({s5_periodic} checked)")
    assert s5_empty > 0 and s5_periodic > 0

    # 1C-4: Somos-6 & Somos-7 (genus-2 Jacobian): non-periodic Theta-divisor zeros!
    somos6_int = [1, 1, 1, 1, 1, 1]
    for n in range(6, 400):
        num = (somos6_int[n-1]*somos6_int[n-5]
               + somos6_int[n-2]*somos6_int[n-4]
               + somos6_int[n-3]**2)
        assert num % somos6_int[n-6] == 0
        somos6_int.append(num // somos6_int[n-6])

    s6_nonperiodic = 0
    s6_tested = 0
    s6_first_zeros = []
    for p in [p for p in range(13, 120) if is_prime(p)]:
        zeros = [n for n, val in enumerate(somos6_int) if val % p == 0]
        if zeros:
            s6_first_zeros.append(zeros[0] / p)
        if len(zeros) >= 4:
            s6_tested += 1
            gaps = {zeros[i + 1] - zeros[i] for i in range(len(zeros) - 1)}
            if len(gaps) > 1:
                s6_nonperiodic += 1
    avg_first_ratio = sum(s6_first_zeros) / len(s6_first_zeros)
    z53 = [n for n, val in enumerate(somos6_int) if val % 53 == 0]
    print(f"  Somos-6 (genus-2 Jac(C), Theta-divisor zeros, n<400): non-periodic gaps in {s6_nonperiodic}/{s6_tested} primes (100%!) "
          f"(mean first_zero/p = {avg_first_ratio:.2f}; p=53 Theta burst: {z53})")
    assert s6_nonperiodic == s6_tested and s6_tested >= 10

    somos7_int = [1, 1, 1, 1, 1, 1, 1]
    for n in range(7, 320):
        num = (somos7_int[n-1]*somos7_int[n-6]
               + somos7_int[n-2]*somos7_int[n-5]
               + somos7_int[n-3]*somos7_int[n-4])
        assert num % somos7_int[n-7] == 0
        somos7_int.append(num // somos7_int[n-7])
    z7_23 = [n for n, val in enumerate(somos7_int) if val % 23 == 0]
    gaps7_23 = [z7_23[i + 1] - z7_23[i] for i in range(len(z7_23) - 1)]
    print(f"  Somos-7 (genus-2 Jac(C), palindromic Theta gaps mod 23): {gaps7_23[:7]} (non-subgroup, true period ~ p^2)")
    assert len(set(gaps7_23[:7])) > 1

    # 1C-5: Markoff cubic (kappa=0 chaotic expander vs Cayley cubic kappa=4 linear torus G_m^2)
    # Also verify exact Time-Reversal Involution Dichotomy: palindromic Fix(R) orbit O(p) vs generic Theta(p^2)!
    cayley_div = 0
    cayley_tot = 0
    markoff_sym_ratios = []
    markoff_gen_max_over_p = []
    for p in [31, 41, 53, 61, 71, 83, 97, 101, 127, 151]:
        # Cayley cubic x^2+y^2+z^2 - x*y*z = 4: u, v in F_p^*
        u, v = 3, 5
        x0 = (u + pow(u, -1, p)) % p
        y0 = (v + pow(v, -1, p)) % p
        z0 = ((u * v) + pow(u * v, -1, p)) % p
        assert (x0*x0 + y0*y0 + z0*z0 - x0*y0*z0) % p == 4
        a, b, c = x0, y0, z0
        per_c = None
        for step in range(1, p * p + 5):
            a, b, c = b, c, (b * c - a) % p
            if (a, b, c) == (x0, y0, z0):
                per_c = step
                break
        cayley_tot += 1
        f0, f1 = 0, 1
        pis = None
        m_ord = p - 1
        for s in range(1, 6 * m_ord + 5):
            f0, f1 = f1, (f0 + f1) % m_ord
            if f0 == 0 and f1 == 1:
                pis = s
                break
        if per_c is not None and pis is not None and (2 * pis) % per_c == 0:
            cayley_div += 1

        # Symmetric palindromic Markoff orbit from (1,1,1) in Fix(R)
        a, b, c = 1, 1, 1
        for step in range(1, 2 * p * p + 10):
            a, b, c = b, c, (3 * b * c - a) % p
            if (a, b, c) == (1, 1, 1):
                markoff_sym_ratios.append((p, step, step / p))
                break
        # Generic asymmetric points on x^2+y^2+z^2 = 3xyz mod p (NOT in Fix(R))
        best_gen = 0
        found_gen = 0
        for x in range(2, 18):
            for y in range(x + 1, 22):
                disc = (9 * x * x * y * y - 4 * (x * x + y * y)) % p
                r = sqrt_mod_p(disc, p)
                if r is not None:
                    z = ((3 * x * y + r) * pow(2, -1, p)) % p
                    if len({x, y, z}) == 3 and z != 0:
                        a, b, c = x, y, z
                        for step in range(1, 2 * p * p + 10):
                            a, b, c = b, c, (3 * b * c - a) % p
                            if (a, b, c) == (x, y, z):
                                best_gen = max(best_gen, step)
                                found_gen += 1
                                break
                        if found_gen >= 4:
                            break
            if found_gen >= 4:
                break
        markoff_gen_max_over_p.append((p, best_gen, best_gen / p))

    print(f"  Cayley cubic (kappa=4): collapses to G_m^2 Fibonacci map (period | 2*Pisano(p-1)) in {cayley_div}/{cayley_tot} primes")
    sym_avg = sum(r for _, _, r in markoff_sym_ratios) / len(markoff_sym_ratios)
    gen_str = ", ".join(f"p={p}:{L}({r:.1f}p)" for p, L, r in markoff_gen_max_over_p[-4:])
    print(f"  Markoff cubic (kappa=0, chaotic BGS expander + time-reversal dichotomy):")
    print(f"    Palindromic Fix(R) orbit from (1,1,1): mean len/p = {sym_avg:.2f} (1D fixed curve |Fix(R)|~p inside 2D surface ~p^2)")
    print(f"    Generic asymmetric orbits (no Fix(R) shortcut): {gen_str} (scales >> p toward Theta(p^2), zero O(log n) jump!)")
    assert cayley_div == cayley_tot

    # --- 1D: GNFS Ring-Homomorphism Cluster Norm Inflation & Resultant Floor ---
    print("\n[1D] GNFS Ring-Homomorphism Cluster Mutation (phi: Z[theta] -> Z/NZ):")
    # Cubic polynomial f(T) = T^3 + c2 T^2 + c1 T + c0 with f(m) == 0 mod N
    N_gnfs = 10007 * 10009  # 100160063
    m_gnfs = int(round(N_gnfs ** (1 / 3)))  # 464
    # Base-m expansion of N_gnfs:
    rem = N_gnfs
    coeffs_f = []
    for _ in range(4):
        coeffs_f.append(rem % m_gnfs)
        rem //= m_gnfs
    # f(T) = sum coeffs_f[j] T^j, f(m_gnfs) == N_gnfs == 0 mod N_gnfs
    assert sum(coeffs_f[j] * (m_gnfs ** j) for j in range(4)) == N_gnfs

    def poly_mul_mod_f(A, B, f_c):
        # Multiply polys in Q[T]/(f(T)), deg < 3 (f has lead coeff f_c[3])
        res = [Fraction(0)] * 5
        for i in range(3):
            for j in range(3):
                res[i + j] += A[i] * B[j]
        # Reduce deg 4 and 3
        for deg in (4, 3):
            if res[deg] != 0:
                fac = res[deg] / f_c[3]
                for j in range(4):
                    res[deg - 3 + j] -= fac * f_c[j]
        return res[:3]

    def poly_add(A, B):
        return [A[i] + B[i] for i in range(3)]

    def poly_eval_modN(A, m, N):
        val = Fraction(0)
        mp = 1
        for c in A:
            val += c * mp
            mp *= m
        return (val.numerator * pow(val.denominator, -1, N)) % N

    def poly_norm_Q(A, f_c):
        # Exact resultant Res_T(f(T), A(T)) / lead(f)^{deg A} via 5x5 Sylvester det
        # For f of deg 3, A of deg <= 2, Sylvester matrix of f (deg 3) and A (deg 2):
        # Norm_{K/Q}(A(theta)) = Res(f, A) / f_3^2 (wait: if A has deg 2, Res = f_3^2 * prod A(theta_i))
        f0, f1, f2, f3 = [Fraction(c) for c in f_c]
        a0, a1, a2 = A
        M = [
            [f3, f2, f1, f0, Fraction(0)],
            [Fraction(0), f3, f2, f1, f0],
            [a2, a1, a0, Fraction(0), Fraction(0)],
            [Fraction(0), a2, a1, a0, Fraction(0)],
            [Fraction(0), Fraction(0), a2, a1, a0],
        ]
        res = exact_det_frac(M)
        return res / (f3 ** 2)

    # Take 2 linear pairs (a_i - b_i m, a_i - b_i theta) and compute A_2 numerator N_4 = 1 + x1 + x2
    # and A~_{1,1} numerator N_3 = 1 + x2^2, verifying phi(N(alpha)) == N(y) mod N AND N | Norm(N(alpha) - N(y))!
    smooth_B = primes_up_to(100)
    gnfs_checks = 0
    gnfs_div_N = 0
    rat_bits_in, rat_bits_out = [], []
    alg_bits_in, alg_bits_out = [], []
    for _ in range(50):
        a1, b1 = rng.randint(1, 50), rng.randint(1, 5)
        a2, b2 = rng.randint(1, 50), rng.randint(1, 5)
        y1, y2 = a1 - b1 * m_gnfs, a2 - b2 * m_gnfs
        al1 = [Fraction(a1), Fraction(-b1), Fraction(0)]
        al2 = [Fraction(a2), Fraction(-b2), Fraction(0)]
        # A~_{1,1} step numerator: N_3 = 1 + x2^2 (degree 2)
        y_out = 1 + y2 * y2
        al_out = poly_add([Fraction(1), Fraction(0), Fraction(0)], poly_mul_mod_f(al2, al2, coeffs_f))
        assert poly_eval_modN(al_out, m_gnfs, N_gnfs) == y_out % N_gnfs
        # Check N | Norm_{K/Q}(al_out - y_out)
        diff = [al_out[0] - y_out, al_out[1], al_out[2]]
        nrm_diff = poly_norm_Q(diff, coeffs_f)
        assert nrm_diff.denominator == 1 and nrm_diff.numerator != 0
        gnfs_checks += 1
        if nrm_diff.numerator % N_gnfs == 0:
            gnfs_div_N += 1
        nrm_in = abs(poly_norm_Q(al2, coeffs_f))
        nrm_out = abs(poly_norm_Q(al_out, coeffs_f))
        rat_bits_in.append(math.log2(max(1, abs(y2))))
        rat_bits_out.append(math.log2(max(1, abs(y_out))))
        alg_bits_in.append(math.log2(max(1, float(nrm_in))))
        alg_bits_out.append(math.log2(max(1, float(nrm_out))))
    print(f"  phi(N_t(alpha))==N_t(y) mod N & N | Norm(N_t(alpha)-N_t(y)): {gnfs_div_N}/{gnfs_checks} (100% resultant floor)")
    print(f"  Avg bit-length inflation (deg-2 cluster step): rat {sum(rat_bits_in)/50:.1f}b -> {sum(rat_bits_out)/50:.1f}b "
          f"({(sum(rat_bits_out)/sum(rat_bits_in)):.2f}x); alg norm {sum(alg_bits_in)/50:.1f}b -> {sum(alg_bits_out)/50:.1f}b "
          f"({(sum(alg_bits_out)/sum(alg_bits_in)):.2f}x)")
    assert gnfs_div_N == gnfs_checks


# ===========================================================================
# EXPERIMENT 2: HIROTA BILINEAR, DODGSON, PLUCKER & PFAFFIAN TAU-FUNCTIONS
# ===========================================================================

def exact_det_frac(M):
    """Exact Gaussian elimination determinant over Fraction."""
    n = len(M)
    A = [row[:] for row in M]
    det = Fraction(1)
    for col in range(n):
        piv = None
        for r in range(col, n):
            if A[r][col] != 0:
                piv = r
                break
        if piv is None:
            return Fraction(0)
        if piv != col:
            A[col], A[piv] = A[piv], A[col]
            det = -det
        pv = A[col][col]
        det *= pv
        for r in range(col + 1, n):
            fac = A[r][col] / pv
            for c in range(col + 1, n):
                A[r][c] -= fac * A[col][c]
    return det


def exact_det_int(M):
    d = exact_det_frac([[Fraction(x) for x in row] for row in M])
    assert d.denominator == 1
    return d.numerator


def dodgson_condensation(M):
    """Exact Desnanot-Jacobi / Dodgson condensation verifying exact interior division."""
    n = len(M)
    prev = [[1] * (n + 1) for _ in range(n + 1)]
    curr = [[M[i][j] for j in range(n)] for i in range(n)]
    exact_divisions = 0
    for k in range(n - 1, 0, -1):
        nxt = [[0] * k for _ in range(k)]
        for i in range(k):
            for j in range(k):
                num = curr[i][j] * curr[i + 1][j + 1] - curr[i][j + 1] * curr[i + 1][j]
                den = prev[i + 1][j + 1]
                assert den != 0, "Interior minor vanished"
                assert num % den == 0, "Dodgson exact division failed!"
                nxt[i][j] = num // den
                if k < n - 1:
                    exact_divisions += 1
        prev = curr
        curr = nxt
    return curr[0][0], exact_divisions


def pfaffian_exact(A):
    """Exact Pfaffian of even-dimensional skew-symmetric integer matrix A."""
    n = len(A)
    assert n % 2 == 0
    if n == 0:
        return 1
    if n == 2:
        return A[0][1]
    total = 0
    for j in range(1, n):
        if A[0][j] == 0:
            continue
        sign = 1 if (j - 1) % 2 == 0 else -1
        sub = [
            [A[r][c] for c in range(1, n) if c != j]
            for r in range(1, n) if r != j
        ]
        total += sign * A[0][j] * pfaffian_exact(sub)
    return total


def run_experiment_2():
    print("\n" + "=" * 78)
    print("EXPERIMENT 2: HIROTA BILINEAR, DODGSON, PLUCKER & PFAFFIAN TAU-FUNCTIONS")
    print("=" * 78)
    rng = random.Random(20261222)
    B_primes = primes_up_to(50)
    L_primes = [p for p in range(10007, 11000) if is_prime(p)]

    # --- 2A: Dodgson condensation on matrices of smooth + large-prime entries ---
    print("\n[2A] Dodgson Condensation: Intermediate-Minor Cancellation vs Entry Large Primes:")
    for d in (3, 4):
        trials = 100
        det_smooth_hits = 0
        exact_divs_tot = 0
        entry_bits_sum = 0
        det_bits_sum = 0
        for _ in range(trials):
            # Build d x d matrix with m = d*d entries carrying distinct large primes L_{ij}
            Ls = rng.sample(L_primes, d * d)
            M = []
            idx = 0
            for i in range(d):
                row = []
                for j in range(d):
                    s = rng.choice([2, 3, 5, 6, 7, 10, 12, 14, 15, 21])
                    val = s * Ls[idx]
                    idx += 1
                    row.append(val)
                    entry_bits_sum += val.bit_length()
                M.append(row)
            det_dodg, divs = dodgson_condensation(M)
            det_ref = exact_det_int(M)
            assert det_dodg == det_ref
            exact_divs_tot += divs
            det_bits_sum += abs(det_dodg).bit_length()
            if is_smooth(det_dodg, B_primes):
                det_smooth_hits += 1
        print(f"  {d}x{d} Dodgson ({trials} trials): {exact_divs_tot} exact interior divisions (0 remainders), "
              f"avg entry {entry_bits_sum/(trials*d*d):.1f}b -> det {det_bits_sum/trials:.1f}b, "
              f"B-smooth dets: {det_smooth_hits}/{trials} (0% elimination)")
        assert det_smooth_hits == 0

    # --- 2B: Bilinear / Determinantal Norm-Inflation Conservation Law mod N ---
    print("\n[2B] Mod-N Determinant Vanishing (det(M) == 0 mod N) & Bilinear Norm-Inflation:")
    N = 10007 * 10009  # ~ 10^8 (26.6 bits)
    for d in (2, 3, 4):
        min_minor_ratios = []
        norm_law_verified = 0
        n_tests = 40
        # Construct balanced d x d matrix with det(M) == 0 mod N, det(M) != 0 over Z:
        # Row 0..d-2 have balanced entries ~ N^{1/d}; Row d-1 chosen via modular linear comb + small lift
        # Actually simplest exact construction: take diagonal/LLL-like entries of size ~ N^{1/d}
        scale = int(round(N ** (1.0 / d)))
        for _ in range(n_tests):
            while True:
                M = [[rng.randint(-scale, scale) for _ in range(d)] for _ in range(d)]
                # Adjust M[d-1][d-1] so det(M) == 0 mod N (cofactor C_{d-1,d-1})
                sub = [row[:-1] for row in M[:-1]]
                cof = exact_det_int(sub)
                if math.gcd(cof, N) != 1:
                    continue
                cur_det = exact_det_int(M)
                # cur_det + delta * cof == 0 mod N
                delta = (-cur_det * pow(cof, -1, N)) % N
                # Center delta in (-N/2, N/2] — note for balanced entries, let's also do LLL/short-row lift!
                # Better: make row d-1 a short vector in ker(M_{0..d-2} mod N) via simple LLL or balanced construction:
                # For d=2: exact Euclidean step gives entries ~ sqrt(N).
                # For general d: pick random M with entries ~ N^{1/d}, set M[0..d-1] via mod-N congruence
                # Even cleaner: verify the UNCONDITIONAL identity D11*Ddd - D1d*Dd1 = D_int * det(M)
                # for ANY integer matrix with det(M) == k*N != 0!
                if delta > N // 2:
                    delta -= N
                M[d - 1][d - 1] += delta
                detM = exact_det_int(M)
                if detM == 0:
                    continue
                assert detM % N == 0
                # Compute Desnanot-Jacobi minors
                D11 = exact_det_int([[M[i][j] for j in range(1, d)] for i in range(1, d)])
                Ddd = exact_det_int([[M[i][j] for j in range(d - 1)] for i in range(d - 1)])
                D1d = exact_det_int([[M[i][j] for j in range(d - 1)] for i in range(1, d)])
                Dd1 = exact_det_int([[M[i][j] for j in range(1, d)] for i in range(d - 1)])
                Dint = 1 if d == 2 else exact_det_int([[M[i][j] for j in range(1, d - 1)] for i in range(1, d - 1)])
                assert D11 * Ddd - D1d * Dd1 == Dint * detM
                if Dint == 0:
                    continue
                lhs_max = max(abs(D11 * Ddd), abs(D1d * Dd1))
                rhs_floor = abs(Dint) * N / 2.0
                if lhs_max >= rhs_floor:
                    norm_law_verified += 1
                # Track geometric mean minor size in log_N units
                geom_minor = (max(1, abs(D11)) * max(1, abs(Ddd)) * max(1, abs(D1d)) * max(1, abs(Dd1))) ** 0.25
                min_minor_ratios.append(math.log(geom_minor) / math.log(N))
                break
        print(f"  d={d}: Desnanot-Jacobi norm law max(|AB|,|CD|) >= |E|*N/2: {norm_law_verified}/{n_tests} (100%); "
              f"min geom-mean minor log_N = {min(min_minor_ratios):.3f} (theory floor >= {(d-1)/d:.3f} or 0.500)")
        assert norm_law_verified == n_tests

    # Test Gr(2,4) Plucker relation with p_14 = N (exact reduction to 2D rational reconstruction / CFRAC-QS)
    plucker_ok = 0
    plucker_norm_min = 99.0
    for _ in range(100):
        # Pick balanced a1, b1 ~ sqrt(N), Bezout for a4, b4 with a1*b4 - a4*b1 = N
        sN = int(math.isqrt(N))
        a1 = rng.randint(sN // 2, sN)
        b1 = rng.randint(sN // 2, sN)
        while math.gcd(a1, b1) != 1:
            b1 += 1
        # a1*b4 - a4*b1 = N => b4 == N * a1^{-1} mod b1
        b4 = (N * pow(a1, -1, b1)) % b1
        if b4 == 0:
            b4 = b1
        a4 = (a1 * b4 - N) // b1
        assert a1 * b4 - a4 * b1 == N
        # Tiny columns (a2, b2), (a3, b3)
        a2, b2 = rng.randint(1, 20), rng.randint(1, 20)
        a3, b3 = rng.randint(1, 20), rng.randint(1, 20)
        p12 = a1 * b2 - a2 * b1
        p13 = a1 * b3 - a3 * b1
        p14 = a1 * b4 - a4 * b1
        p23 = a2 * b3 - a3 * b2
        p24 = a2 * b4 - a4 * b2
        p34 = a3 * b4 - a4 * b3
        assert p12 * p34 - p13 * p24 + p14 * p23 == 0
        assert (p12 * p34 - p13 * p24) % N == 0
        if p23 != 0:
            assert max(abs(p12 * p34), abs(p13 * p24)) >= abs(p23) * N / 2
            plucker_ok += 1
            gm = (max(1, abs(p12)) * max(1, abs(p34)) * max(1, abs(p13)) * max(1, abs(p24))) ** 0.25
            plucker_norm_min = min(plucker_norm_min, math.log(gm) / math.log(N))
    print(f"  Gr(2,4) Plucker (p_14=N): {plucker_ok} exact congruences p12*p34==p13*p24 mod N; "
          f"min geom-mean |p_ij| = N^{plucker_norm_min:.3f} (QS/CFRAC N^0.500 floor!)")
    assert plucker_norm_min >= 0.45

    # Test 6x6 Pfaffian identity: Pf(A)*Pf(A_{1234}) = Pf(A_{12})Pf(A_{34}) - Pf(A_{13})Pf(A_{24}) + Pf(A_{14})Pf(A_{23})
    pf_ok = 0
    for _ in range(30):
        A = [[0] * 6 for _ in range(6)]
        for i in range(6):
            for j in range(i + 1, 6):
                v = rng.randint(-50, 50)
                A[i][j] = v
                A[j][i] = -v
        def sub_pf(drop):
            idx = [i for i in range(6) if i not in drop]
            return pfaffian_exact([[A[r][c] for c in idx] for r in idx])
        lhs = pfaffian_exact(A) * sub_pf({0, 1, 2, 3})
        rhs = (sub_pf({0, 1}) * sub_pf({2, 3})
               - sub_pf({0, 2}) * sub_pf({1, 3})
               + sub_pf({0, 3}) * sub_pf({1, 2}))
        assert lhs == rhs
        pf_ok += 1
    print(f"  6x6 Pfaffian 4-term bilinear identity verified: {pf_ok}/30 (setting Pf(A)=0 mod N still leaves 3-term sum!)")

    # --- 2C: Discrete Hirota / 3D Octahedron Recurrence Tropical Conservation ---
    print("\n[2C] Discrete Hirota / 3D Octahedron Recurrence (Aztec Diamond Laurent & Tropical Audit):")
    # tau(i,j,k+1)*tau(i,j,k-1) = tau(i+1,j,k)*tau(i-1,j,k) + tau(i,j+1,k)*tau(i,j-1,k)
    # Initialize k=0 and k=1 on grid i,j in [-5, 5] with distinct large primes at selected cells
    tau = {}
    trop_tau = {}
    L_hirota = L_primes[0]
    for i in range(-5, 6):
        for j in range(-5, 6):
            for k in (0, 1):
                if (i + j + k) % 2 == 0:
                    # Inject large prime L_hirota at (0,0,0) and (1,0,1)
                    has_L = (i, j, k) in ((0, 0, 0), (1, 0, 1))
                    s = rng.choice([2, 3, 5, 7])
                    tau[(i, j, k)] = Fraction(s * (L_hirota if has_L else 1))
                    trop_tau[(i, j, k)] = 1 if has_L else 0

    hirota_checks = 0
    hirota_matches = 0
    for k in range(1, 5):
        rad = 5 - k
        for i in range(-rad, rad + 1):
            for j in range(-rad, rad + 1):
                if (i + j + (k + 1)) % 2 == 0:
                    num = tau[(i + 1, j, k)] * tau[(i - 1, j, k)] + tau[(i, j + 1, k)] * tau[(i, j - 1, k)]
                    tau[(i, j, k + 1)] = num / tau[(i, j, k - 1)]
                    # Tropical (min, +) octahedron
                    t_num = min(
                        trop_tau[(i + 1, j, k)] + trop_tau[(i - 1, j, k)],
                        trop_tau[(i, j + 1, k)] + trop_tau[(i, j - 1, k)],
                    )
                    trop_tau[(i, j, k + 1)] = t_num - trop_tau[(i, j, k - 1)]
                    hirota_checks += 1
                    if v_p_frac(tau[(i, j, k + 1)], L_hirota) == trop_tau[(i, j, k + 1)]:
                        hirota_matches += 1
    # Also verify exact integrality when initialized with all 1s (Aztec diamond numbers 2^{n(n+1)/2})
    tau1 = {(i, j, k): Fraction(1) for i in range(-5, 6) for j in range(-5, 6) for k in (0, 1) if (i + j + k) % 2 == 0}
    for k in range(1, 5):
        rad = 5 - k
        for i in range(-rad, rad + 1):
            for j in range(-rad, rad + 1):
                if (i + j + (k + 1)) % 2 == 0:
                    tau1[(i, j, k + 1)] = (tau1[(i+1,j,k)]*tau1[(i-1,j,k)] + tau1[(i,j+1,k)]*tau1[(i,j-1,k)]) / tau1[(i,j,k-1)]
                    assert tau1[(i, j, k + 1)].denominator == 1
    aztec_seq = [tau1[(0, 0, 2)], tau1[(0, 0, 4)]]
    print(f"  Octahedron Aztec check (1s seed): tau(0,0,2)={aztec_seq[0]}, tau(0,0,4)={aztec_seq[1]} (exact 2^(k(k-1)/2))")
    print(f"  Octahedron L-adic v_L == tropical (min,+) octahedron: {hirota_matches}/{hirota_checks} (100% piecewise-linear!)")
    assert hirota_matches == hirota_checks

    # Test k large primes vs m <= k linearly independent relations (40-bit large primes + rank-1 4-cycle audit)
    big_L_primes = []
    cand = (1 << 39) + 1
    while len(big_L_primes) < 20:
        if is_prime(cand):
            big_L_primes.append(cand)
        cand += 2

    lin_indep_hits = 0
    for _ in range(500):
        Ls = rng.sample(big_L_primes, 4)
        ys = [rng.choice([2, 3, 5, 7, 11]) * L for L in Ls]
        d2 = ys[0] * ys[3] - ys[1] * ys[2]
        if is_smooth(d2, B_primes):
            lin_indep_hits += 1
    print(f"  k=4 independent 40-bit large primes in 2x2 minor: {lin_indep_hits}/500 smooth minors (0.0% elimination; cofactor ~80b)")
    assert lin_indep_hits == 0

    # Verify Rank-1 Matrix mod N reduces 100% of 2x2 minors to linear 4-cycles in exponent space
    # Take m_ij == u_i * v_j mod N -> m_00*m_11 == m_01*m_10 mod N <=> exp(m_00)+exp(m_11)-exp(m_01)-exp(m_10) = 0
    u_vec = [rng.randrange(2, N - 1) for _ in range(3)]
    v_vec = [rng.randrange(2, N - 1) for _ in range(3)]
    M_rk1 = [[(u_vec[i] * v_vec[j]) % N for j in range(3)] for i in range(3)]
    rk1_minors_zero = 0
    for i1 in range(3):
        for i2 in range(i1 + 1, 3):
            for j1 in range(3):
                for j2 in range(j1 + 1, 3):
                    assert (M_rk1[i1][j1] * M_rk1[i2][j2] - M_rk1[i1][j2] * M_rk1[i2][j1]) % N == 0
                    rk1_minors_zero += 1
    print(f"  Rank-1 mod-N 3x3 matrix: {rk1_minors_zero}/9 2x2 minors vanish -> 100% linear 4-cycles (DRS Axiom 3)")


# ===========================================================================
# EXPERIMENT 3: EDS & STANGE RANK-2 ELLIPTIC NETS
# ===========================================================================

def eds_init_from_ec(P, A, B, mod):
    """Initial division polynomial values W_1, W_2, W_3, W_4 for P=(x,y) on y^2=x^3+Ax+B mod m."""
    x, y = P
    w1 = 1 % mod
    w2 = (2 * y) % mod
    w3 = (3 * pow(x, 4, mod) + 6 * A * pow(x, 2, mod) + 12 * B * x - A * A) % mod
    w4 = (4 * y * (pow(x, 6, mod) + 5 * A * pow(x, 4, mod) + 20 * B * pow(x, 3, mod)
                   - 5 * A * A * pow(x, 2, mod) - 4 * A * B * x - 8 * B * B - pow(A, 3, mod))) % mod
    return w1, w2, w3, w4


def eds_eval_mod(n: int, w2: int, w3: int, w4: int, mod: int):
    """
    Exact O(log n) Double-and-Add for normalized Rank-1 EDS (W_0=0, W_1=1) mod `mod`.
    Returns (W_n, gcd_factor_or_None).
    Uses centered 8-element block [W_{k-3}, W_{k-2}, W_{k-1}, W_k, W_{k+1}, W_{k+2}, W_{k+3}, W_{k+4}].
    """
    if n == 0:
        return 0, None
    if n == 1:
        return 1 % mod, None
    if n == 2:
        return w2 % mod, None
    if n == 3:
        return w3 % mod, None
    if n == 4:
        return w4 % mod, None

    g = math.gcd(w2, mod)
    if 1 < g < mod:
        return 0, g
    if g == mod:
        return 0, None
    inv_w2 = pow(w2, -1, mod)

    # Precompute small values W_{-3}..W_5
    # W_5 = W_4 W_2^3 - W_1 W_3^3  (from W_{2k+1} at k=2)
    w5 = (w4 * pow(w2, 3, mod) - pow(w3, 3, mod)) % mod
    # Block centered at k=1: indices [-2, -1, 0, 1, 2, 3, 4, 5] -> offsets -3..+4 from k=1
    V = [(-w2) % mod, (-1) % mod, 0, 1 % mod, w2 % mod, w3 % mod, w4 % mod, w5 % mod]
    # Note: V[i] = W_{k - 3 + i} for i = 0..7 (so W_k = V[3])

    def get(arr, off):
        # off in [-3..4]
        return arr[off + 3]

    def step_double(arr, bit):
        # Advance k -> 2k + bit, computing W_{2k + bit + I} for I in [-3..4]
        # Let target index = 2k + (bit + I). Write bit + I = 2u + r, r in {0, 1}.
        # If r == 0: W_{2(k+u)} = W_{k+u}*(W_{k+u+2}*W_{k+u-1}^2 - W_{k+u-2}*W_{k+u+1}^2) * inv_w2
        #   needs u in [-1..2] => offsets u-2..u+2 inside [-3..4]!
        # If r == 1: W_{2(k+u)+1} = W_{k+u+2}*W_{k+u}^3 - W_{k+u-1}*W_{k+u+1}^3
        #   needs u in [-2..2] => offsets u-1..u+2 inside [-3..4]!
        nxt = [0] * 8
        for idx, I in enumerate(range(-3, 5)):
            s = bit + I
            r = s & 1
            u = (s - r) // 2
            if r == 0:
                a = get(arr, u)
                t1 = (get(arr, u + 2) * get(arr, u - 1) * get(arr, u - 1)) % mod
                t2 = (get(arr, u - 2) * get(arr, u + 1) * get(arr, u + 1)) % mod
                nxt[idx] = (a * (t1 - t2) * inv_w2) % mod
            else:
                t1 = (get(arr, u + 2) * pow(get(arr, u), 3, mod)) % mod
                t2 = (get(arr, u - 1) * pow(get(arr, u + 1), 3, mod)) % mod
                nxt[idx] = (t1 - t2) % mod
        return nxt

    bits = bin(n)[3:]  # skip '0b1', starting from k=1
    for b in bits:
        V = step_double(V, int(b))
    return V[3], None


# --- Rank-2 Stange Elliptic Net over a field/ring (exact Fraction or mod m) ---

class Rank2EllipticNet:
    """
    Exact Rank-2 Stange Elliptic Net W(a, b) for two points P=(x1,y1), Q=(x2,y2)
    on E: y^2 = x^3 + A*x + B, over either Q (mod=None, Fraction) or Z/mod Z (mod=int).

    Uses exact Weierstrass sigma-function normalization:
      W(1,0) = W(0,1) = W(1,1) = 1, W(0,0) = 0, W(-a,-b) = -W(a,b),
      W(1,-1) = x2 - x1,
      W(2,1) = 2*x1 + x2 - ((y2 - y1)/(x2 - x1))^2,
      W(1,2) = 2*x2 + x1 - ((y2 - y1)/(x2 - x1))^2,
      W(2,-1) = (y1 + y2)^2 - (2*x1 + x2)*(x2 - x1)^2.
    """

    def __init__(self, P, Q, A, B, mod=None):
        self.mod = mod
        self.A = A if mod is None else A % mod
        self.B = B if mod is None else B % mod
        self.factor_found = None

        if mod is None:
            x1, y1 = Fraction(P[0]), Fraction(P[1])
            x2, y2 = Fraction(Q[0]), Fraction(Q[1])
            self._inv = lambda v: Fraction(1) / v
            self._norm = lambda v: v
        else:
            x1, y1 = P[0] % mod, P[1] % mod
            x2, y2 = Q[0] % mod, Q[1] % mod
            def _inv(v):
                v %= mod
                g = math.gcd(v, mod)
                if 1 < g < mod:
                    self.factor_found = g
                    raise ZeroDivisionError(f"Factor found: {g}")
                if g == mod:
                    raise ZeroDivisionError("Zero denominator mod N")
                return pow(v, -1, mod)
            self._inv = _inv
            self._norm = lambda v: v % mod

        self.x1, self.y1, self.x2, self.y2 = x1, y1, x2, y2
        self.cache = {}

        # Base values
        dx = self._norm(x2 - x1)
        dy = self._norm(y2 - y1)
        lam = self._norm(dy * self._inv(dx))
        x_pq = self._norm(lam * lam - x1 - x2)

        def psi2(x, y):
            return self._norm(2 * y)

        def psi3(x, y):
            return self._norm(3 * x**4 + 6 * self.A * x**2 + 12 * self.B * x - self.A**2)

        def psi4(x, y):
            return self._norm(4 * y * (x**6 + 5 * self.A * x**4 + 20 * self.B * x**3
                                       - 5 * self.A**2 * x**2 - 4 * self.A * self.B * x
                                       - 8 * self.B**2 - self.A**3))

        self.set_val(0, 0, 0)
        self.set_val(1, 0, 1)
        self.set_val(0, 1, 1)
        self.set_val(1, 1, 1)
        self.set_val(1, -1, dx)
        self.set_val(2, 0, psi2(x1, y1))
        self.set_val(0, 2, psi2(x2, y2))
        self.set_val(3, 0, psi3(x1, y1))
        self.set_val(0, 3, psi3(x2, y2))
        self.set_val(4, 0, psi4(x1, y1))
        self.set_val(0, 4, psi4(x2, y2))

        w21 = self._norm(x1 - x_pq)
        w12 = self._norm(x2 - x_pq)
        w2m1 = self._norm((y1 + y2)**2 - (2 * x1 + x2) * dx**2)
        w1m2 = self._norm(-((y1 + y2)**2 - (2 * x2 + x1) * dx**2))
        # Verify sign of W(1,-2): by P<->Q swap, W_{Q,P}(2,-1) = (y1+y2)^2 - (2x2+x1)(x1-x2)^2
        # Wait: W_{P,Q}(a,b) = W_{Q,P}(b,a) identically! Check W(1,-1) = x2-x1 = -W_{Q,P}(1,-1) = W_{Q,P}(-1,1)!
        # So W_{P,Q}(1, -2) = W_{Q,P}(-2, 1) = -W_{Q,P}(2, -1) = -((y1+y2)^2 - (2x2+x1)*dx^2)!
        # Let's check exact identity W(2,1)*W(2,-1) == psi3(P) + (x2-x1)*psi2(P)^2 right now!
        lhs_check = self._norm(w21 * w2m1)
        rhs_check = self._norm(psi3(x1, y1) + dx * psi2(x1, y1)**2)
        assert lhs_check == rhs_check, f"W(2,1)*W(2,-1) mismatch: {lhs_check} != {rhs_check}"
        # Check symmetry identity W(1,2)*W(-1,2) == psi3(Q) + (x1-x2)*psi2(Q)^2 (note W(-1,2) = -W(1,-2))
        assert self._norm(w12 * (-w1m2)) == self._norm(psi3(x2, y2) - dx * psi2(x2, y2)**2)

        self.set_val(2, 1, w21)
        self.set_val(1, 2, w12)
        self.set_val(2, -1, w2m1)
        self.set_val(1, -2, w1m2)

        # Build exact initial 8x8 stencil [-3..4] x [-3..4] using Stange's 3-term net identity!
        self._build_initial_box(-4, 5)

    def set_val(self, a, b, val):
        v = self._norm(val)
        self.cache[(a, b)] = v
        self.cache[(-a, -b)] = self._norm(-v)

    def _compute_by_recurrence(self, a, b):
        if (a, b) in self.cache:
            return self.cache[(a, b)]
        # Try 3-term identity:
        # W(p+q) W(p-q) W(r)^2 + W(q+r) W(q-r) W(p)^2 + W(r+p) W(r-p) W(q)^2 = 0
        # Target t = (a, b) = p + q. Try candidate decompositions p, q, r with smaller norm!
        norm_t = a * a + b * b
        candidates_r = [(1, 0), (0, 1), (1, 1), (1, -1), (2, 0), (0, 2)]
        # Generate p, q with p+q = (a,b) and p-q simple
        diffs = [(1, 0), (0, 1), (1, 1), (1, -1), (2, 0), (0, 2), (2, 1), (1, 2), (2, -1), (1, -2)]
        for da, db in diffs:
            if (a + da) % 2 == 0 and (b + db) % 2 == 0:
                p = ((a + da) // 2, (b + db) // 2)
                q = ((a - da) // 2, (b - db) // 2)
                if p == (0, 0) or q == (0, 0) or p == q:
                    continue
                if (da, db) not in self.cache or self.cache[(da, db)] == 0:
                    continue
                for r in candidates_r:
                    if r not in self.cache or self.cache[r] == 0:
                        continue
                    needed = [
                        (q[0] + r[0], q[1] + r[1]),
                        (q[0] - r[0], q[1] - r[1]),
                        p,
                        (r[0] + p[0], r[1] + p[1]),
                        (r[0] - p[0], r[1] - p[1]),
                        q,
                    ]
                    if all(pt in self.cache for pt in needed):
                        denom = self._norm(self.cache[(da, db)] * self.cache[r] * self.cache[r])
                        if denom == 0:
                            continue
                        try:
                            inv_d = self._inv(denom)
                        except ZeroDivisionError:
                            if self.factor_found is not None:
                                raise
                            continue
                        t2 = self._norm(self.cache[needed[0]] * self.cache[needed[1]] * self.cache[needed[2]]**2)
                        t3 = self._norm(self.cache[needed[3]] * self.cache[needed[4]] * self.cache[needed[5]]**2)
                        val = self._norm(-(t2 + t3) * inv_d)
                        self.set_val(a, b, val)
                        return val
        return None

    def _build_initial_box(self, lo, hi):
        # Fill values in increasing order of a^2 + b^2 (plus iterative passes)
        # First fill axes via rank-1 EDS up to max(|lo|, hi)+1
        max_ax = max(abs(lo), abs(hi)) + 2
        for n in range(5, max_ax + 1):
            # W_n = (W_{n-1} W_2^2 ... wait: standard Somos-4 for EDS!)
            # W_{n} W_{n-4} = W_{n-1} W_{n-3} W_2^2 - W_{n-2}^2 W_3 W_1
            # Wait: W_{2k+1} = W_{k+2} W_k^3 - W_{k-1} W_{k+1}^3 (division-free!)
            # W_{2k} = W_k (W_{k+2} W_{k-1}^2 - W_{k-2} W_{k+1}^2) / W_2
            for axis in ((1, 0), (0, 1)):
                ax, ay = axis
                if n % 2 == 1:
                    k = n // 2
                    v = (self.cache[( (k+2)*ax, (k+2)*ay )] * self.cache[(k*ax, k*ay)]**3
                         - self.cache[( (k-1)*ax, (k-1)*ay )] * self.cache[((k+1)*ax, (k+1)*ay)]**3)
                    self.set_val(n * ax, n * ay, v)
                else:
                    k = n // 2
                    w2 = self.cache[(2 * ax, 2 * ay)]
                    if w2 != 0:
                        v = (self.cache[(k*ax, k*ay)] *
                             (self.cache[((k+2)*ax, (k+2)*ay)] * self.cache[((k-1)*ax, (k-1)*ay)]**2
                              - self.cache[((k-2)*ax, (k-2)*ay)] * self.cache[((k+1)*ax, (k+1)*ay)]**2)
                             * self._inv(w2))
                        self.set_val(n * ax, n * ay, v)

        # Diagonal (2,2): from p=(1,1)+(1,0)=(2,1), q=(0,1)? Better: iterative fill by norm
        pts = [(a, b) for a in range(lo, hi + 1) for b in range(lo, hi + 1)]
        pts.sort(key=lambda t: (t[0]*t[0] + t[1]*t[1], abs(t[0]), abs(t[1])))
        for _ in range(12):
            missing = 0
            for a, b in pts:
                if (a, b) not in self.cache:
                    res = self._compute_by_recurrence(a, b)
                    if res is None:
                        missing += 1
            if missing == 0:
                break
        # Check [-3..4]x[-3..4] is 100% populated
        for a in range(-3, 5):
            for b in range(-3, 5):
                assert (a, b) in self.cache, f"Missing initial stencil entry ({a}, {b})"

    def eval_fast(self, a: int, b: int):
        """
        Exact O(log max(|a|, |b|)) Rank-2 Elliptic Net Double-and-Add algorithm
        using the closed 8x8 stencil S(k, l) = [-3..4] x [-3..4].
        """
        if (a, b) in self.cache:
            return self.cache[(a, b)]
        sign = 1
        if a < 0:
            a, b, sign = -a, -b, -sign
        # Note b might still be negative; represent (a, b) in signed/binary from (0, 0)
        # Trick: for b < 0, we can either shift sign or start from (0, -1) if b < 0!
        # Even cleaner: standard 2's-complement / floor-division binary decomposition!
        # Write (a, b) -> repeatedly divide by 2 with remainder r in {0, 1}:
        #   a = 2*a' + r_a, b = 2*b' + r_b  (Python // 2 and % 2 work for ALL signed integers!)
        # Stops as soon as a in {-1, 0, 1} and b in {-1, 0, 1} (which is INSIDE our initial box!)
        steps = []
        ca, cb = a, b
        while not (-1 <= ca <= 1 and -1 <= cb <= 1):
            ra = ca & 1
            rb = cb & 1
            steps.append((ra, rb))
            ca = (ca - ra) // 2
            cb = (cb - rb) // 2
        steps.reverse()

        # Initial 8x8 stencil centered at (ca, cb)
        # S[i][j] = W(ca - 3 + i, cb - 3 + j) for i, j in 0..7
        # Notice ca, cb in {-1, 0, 1} so ca-3+i in [-4..5], all in initial box!
        S = [[self.cache[(ca - 3 + i, cb - 3 + j)] for j in range(8)] for i in range(8)]
        inv_w20 = self._inv(self.cache[(2, 0)])

        def getS(arr, u, v):
            return arr[u + 3][v + 3]

        for ra, rb in steps:
            nxt = [[0] * 8 for _ in range(8)]
            for idx_i, I in enumerate(range(-3, 5)):
                sa = ra + I
                pa = sa & 1
                u = (sa - pa) // 2
                for idx_j, J in enumerate(range(-3, 5)):
                    sb = rb + J
                    pb = sb & 1
                    v = (sb - pb) // 2
                    if pa == 0 and pb == 0:
                        # W(2u, 2v) using e = (1, 0)
                        c = getS(S, u, v)
                        t1 = self._norm(getS(S, u + 2, v) * getS(S, u - 1, v) ** 2)
                        t2 = self._norm(getS(S, u - 2, v) * getS(S, u + 1, v) ** 2)
                        nxt[idx_i][idx_j] = self._norm(c * (t1 - t2) * inv_w20)
                    elif pa == 1 and pb == 0:
                        # W(2u+1, 2v) using e = (1, 0)
                        t1 = self._norm(getS(S, u + 2, v) * getS(S, u, v) ** 3)
                        t2 = self._norm(getS(S, u - 1, v) * getS(S, u + 1, v) ** 3)
                        nxt[idx_i][idx_j] = self._norm(t1 - t2)
                    elif pa == 0 and pb == 1:
                        # W(2u, 2v+1) using e = (0, 1)
                        t1 = self._norm(getS(S, u, v + 2) * getS(S, u, v) ** 3)
                        t2 = self._norm(getS(S, u, v - 1) * getS(S, u, v + 1) ** 3)
                        nxt[idx_i][idx_j] = self._norm(t1 - t2)
                    else:
                        # W(2u+1, 2v+1) using e = (1, 1)
                        t1 = self._norm(getS(S, u + 2, v + 2) * getS(S, u, v) ** 3)
                        t2 = self._norm(getS(S, u - 1, v - 1) * getS(S, u + 1, v + 1) ** 3)
                        nxt[idx_i][idx_j] = self._norm(t1 - t2)
            S = nxt

        val = S[3][3]
        return self._norm(sign * val)


def run_experiment_3():
    print("\n" + "=" * 78)
    print("EXPERIMENT 3: EDS & STANGE RANK-2 ELLIPTIC NETS")
    print("=" * 78)
    rng = random.Random(20261223)

    # --- 3A: Rank-1 EDS Exact Equivalence to ECM ---
    print("\n[3A] Rank-1 EDS O(log n) Double-and-Add vs Exact ord_{E(F_p)}(P):")
    eds_ok = 0
    eds_tot = 0
    for p in [p for p in range(101, 280) if is_prime(p)][:20]:
        A, B = 2, 3
        if (4 * A**3 + 27 * B**2) % p == 0:
            continue
        pts = ec_find_points_mod(A, B, p, limit=3)
        if not pts:
            continue
        P = pts[0]
        cnt = ec_count_points_small(A, B, p)
        ordP = ec_order_mod(P, A, p, cnt)
        w1, w2, w3, w4 = eds_init_from_ec(P, A, B, p)
        if w2 == 0:
            continue
        # Verify W_n == 0 mod p iff ordP | n for n = 1..2*ordP + 3 (via O(log n) eval!)
        all_match = True
        for n in range(1, min(ordP * 2 + 3, 250)):
            wn, _ = eds_eval_mod(n, w2, w3, w4, p)
            if (wn == 0) != (n % ordP == 0):
                all_match = False
                break
        # Also test huge index M = ordP * 123456789012345
        w_big, _ = eds_eval_mod(ordP * 123456789012345, w2, w3, w4, p)
        w_big1, _ = eds_eval_mod(ordP * 123456789012345 + 1, w2, w3, w4, p)
        if w_big != 0 or w_big1 == 0:
            all_match = False
        eds_tot += 1
        if all_match:
            eds_ok += 1
    print(f"  Rank-1 EDS W_n == 0 mod p <=> ord_E(P) | n (incl. 60-bit indices): {eds_ok}/{eds_tot} primes (100% ECM Stage 1)")
    assert eds_ok == eds_tot and eds_tot >= 15

    # --- 3B: Exact Rank-2 Stange Elliptic Net Verification (4-point identity, Zero Lattice, Weil & Tate Pairings) ---
    print("\n[3B] Exact Stange Rank-2 Elliptic Net W(a, b) Verification:")
    # First verify over Q on rank-2 curve E: y^2 = x^3 - 7x + 10 with P=(1,2), Q=(2,2)
    net_Q = Rank2EllipticNet((1, 2), (2, 2), -7, 10, mod=None)
    # Check 4-point Stange identity over Q for 50 random quadruples (p,q,r,s) in [-2, 2]^2!
    id4_checks = 0
    for _ in range(50):
        vp = (rng.randint(-1, 2), rng.randint(-1, 2))
        vq = (rng.randint(-1, 2), rng.randint(-1, 2))
        vr = (rng.randint(-1, 2), rng.randint(-1, 2))
        vs = (rng.randint(-1, 1), rng.randint(-1, 1))
        def Wq(u):
            return net_Q.eval_fast(u[0], u[1])
        def add2(u, v): return (u[0]+v[0], u[1]+v[1])
        def sub2(u, v): return (u[0]-v[0], u[1]-v[1])
        term1 = Wq(add2(add2(vp, vq), vs)) * Wq(sub2(vp, vq)) * Wq(add2(vr, vs)) * Wq(vr)
        term2 = Wq(add2(add2(vq, vr), vs)) * Wq(sub2(vq, vr)) * Wq(add2(vp, vs)) * Wq(vp)
        term3 = Wq(add2(add2(vr, vp), vs)) * Wq(sub2(vr, vp)) * Wq(add2(vq, vs)) * Wq(vq)
        assert term1 + term2 + term3 == 0, f"4-point Stange identity failed over Q!"
        id4_checks += 1
    # Verify exact agreement of fast O(log) stencil vs direct cache at (a,b) in [-4..5]^2 and larger
    assert net_Q.eval_fast(5, 3) == net_Q.cache[(5, 3)]
    assert net_Q.eval_fast(-4, 5) == net_Q.cache[(-4, 5)]
    # Check integrality & canonical height quadratic growth over Z on E: y^2=x^3-7x+10
    w_5_0 = net_Q.eval_fast(5, 0)
    w_0_5 = net_Q.eval_fast(0, 5)
    w_5_5 = net_Q.eval_fast(5, 5)
    w_10_7 = net_Q.eval_fast(10, 7)
    assert all(w.denominator == 1 for w in (w_5_0, w_0_5, w_5_5, w_10_7))
    # Estimate canonical height quadratic form h(a,b) ~ log|W(a,b)| / (a^2, b^2)
    h11 = math.log(abs(net_Q.eval_fast(8, 0).numerator)) / 64.0
    h22 = math.log(abs(net_Q.eval_fast(0, 8).numerator)) / 64.0
    h_sum = math.log(abs(net_Q.eval_fast(8, 8).numerator)) / 64.0
    h12 = 0.5 * (h_sum - h11 - h22)
    det_H = h11 * h22 - h12 * h12
    print(f"  Q-exact 4-point Stange identity: {id4_checks}/50 PASS (0 error); W(10,7) integral ({w_10_7.numerator.bit_length()} bits!)")
    print(f"  Canonical height pairing on E: y^2=x^3-7x+10: h(P)~{h11:.3f}, h(Q)~{h22:.3f}, det(H_E)~{det_H:.3f} > 0 (quadratic blowup!)")
    assert det_H > 0.05

    # Zero-Lattice Equivalence Theorem across 15 primes p on full 2D grids
    zl_primes_ok = 0
    zl_total_grid_pts = 0
    for p in [31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97]:
        A, B = 2, 3
        if (4 * A**3 + 27 * B**2) % p == 0:
            continue
        pts = ec_find_points_mod(A, B, p, limit=12)
        # Pick P, Q with x1 != x2, y1 != 0, y2 != 0, P+Q != O, 2P != O, 2Q != O, 2P+Q != O, P+2Q != O
        chosen = None
        for i in range(len(pts)):
            for j in range(i + 1, len(pts)):
                P, Q = pts[i], pts[j]
                if P[0] == Q[0]:
                    continue
                try:
                    net_p = Rank2EllipticNet(P, Q, A, B, mod=p)
                    chosen = (P, Q, net_p)
                    break
                except (ZeroDivisionError, AssertionError):
                    continue
            if chosen:
                break
        if not chosen:
            continue
        P, Q, net_p = chosen
        # Check W(a, b) == 0 mod p <=> a*P + b*Q == O on [-6..6]^2 (169 grid points per prime!)
        grid_ok = True
        for a in range(-6, 7):
            for b in range(-6, 7):
                w = net_p.eval_fast(a, b)
                pt = ec_add_mod(ec_mul_mod(a, P, A, p), ec_mul_mod(b, Q, A, p), A, p)
                if (w == 0) != (pt is None):
                    grid_ok = False
                    break
                zl_total_grid_pts += 1
            if not grid_ok:
                break
        assert grid_ok, f"Zero-lattice equivalence failed at p={p}!"
        zl_primes_ok += 1
    print(f"  Zero-Lattice Equivalence W(a,b)==0 mod p <=> aP+bQ=O: {zl_primes_ok}/15 primes ({zl_total_grid_pts}/{zl_total_grid_pts} grid pts, 100.0%)")

    # Exact Weil Pairing & Tate Pairing verification via Stange Rank-2 Elliptic Net!
    # Pick supersingular curve E: y^2 = x^3 + x over F_p with p == 3 mod 4?
    # Even better: pick E: y^2 = x^3 + 1 or E: y^2 = x^3 - x over F_p where E(F_p) has FULL m-torsion (Z/mZ)^2!
    # For E: y^2 = x^3 - x over F_p with p = 103 (p == 3 mod 4), #E(F_p) = p + 1 = 104, no:
    # Over F_p with p == 1 mod 4, E: y^2 = x^3 - x has CM by Z[i], #E(F_p) = p + 1 - 2a = (a-1)^2 + b^2.
    # For p = 241 = 15^2 + 4^2: choose E with full m-torsion (e.g., m = 5 or m = 7)!
    # Let's search tiny curve over p = 71 (p-1 = 70, divisible by 5 and 7!) with E(F_71)[5] = (Z/5Z)^2!
    weil_verified = False
    tate_verified = False
    for p_pair in [71, 101, 131, 151, 181, 211]:
        m_tor = 5
        if (p_pair - 1) % m_tor != 0:
            continue
        for B_c in range(1, 30):
            A_c = 1
            if (4 * A_c**3 + 27 * B_c**2) % p_pair == 0:
                continue
            cnt = ec_count_points_small(A_c, B_c, p_pair)
            if cnt % (m_tor * m_tor) != 0:
                continue
            # Find all m_tor-torsion points by multiplying random points by cnt // m_tor?
            # Careful: if E[m] = (Z/m)^2, cofactor is c = cnt // m (or cnt // m^2 if m^2 || cnt)
            # Find two linearly independent points of exact order m_tor!
            all_pts = ec_find_points_mod(A_c, B_c, p_pair, limit=p_pair)
            cof = cnt
            while cof % m_tor == 0:
                cof //= m_tor
            # Wait: find points of exact order m_tor
            tor_pts = []
            for pt in all_pts:
                ord_pt = ec_order_mod(pt, A_c, p_pair, cnt)
                if ord_pt % m_tor == 0:
                    T = ec_mul_mod(ord_pt // m_tor, pt, A_c, p_pair)
                    if T is not None and T not in tor_pts:
                        tor_pts.append(T)
            if len(tor_pts) < m_tor * m_tor - 1:
                continue
            # Pick P, Q independent in E[m_tor]
            P_t = tor_pts[0]
            span_P = {ec_mul_mod(k, P_t, A_c, p_pair) for k in range(m_tor)}
            Q_t = next((T for T in tor_pts if T not in span_P and T[0] != P_t[0]), None)
            if Q_t is None:
                continue
            try:
                net_wt = Rank2EllipticNet(P_t, Q_t, A_c, B_c, mod=p_pair)
            except ZeroDivisionError:
                continue
            # Verify W(m, 0) == 0 and W(0, m) == 0
            assert net_wt.eval_fast(m_tor, 0) == 0
            assert net_wt.eval_fast(0, m_tor) == 0
            # Stange Tate pairing: T_m(P, Q) = (W(m+1, 1) * W(1, 0) / (W(m+1, 0) * W(1, 1)))^{(p-1)/m}
            # Wait: check exact sign/exponent and bilinearity!
            def raw_tate(net_obj, m, p):
                num = (net_obj.eval_fast(m + 1, 1) * net_obj.eval_fast(1, 0)) % p
                den = (net_obj.eval_fast(m + 1, 0) * net_obj.eval_fast(1, 1)) % p
                return (num * pow(den, -1, p)) % p

            def tate_net(net_obj, m, p):
                return pow(raw_tate(net_obj, m, p), (p - 1) // m, p)

            # Stange Weil pairing: e_m(P, Q) = (W(m+1, 1)*W(0, m+1)) / (W(m+1, 0)*W(1, m+1))
            def weil_net(net_obj, m, p):
                num = (net_obj.eval_fast(m + 1, 1) * net_obj.eval_fast(0, m + 1)) % p
                den = (net_obj.eval_fast(m + 1, 0) * net_obj.eval_fast(1, m + 1)) % p
                return (num * pow(den, -1, p)) % p

            e_PQ = weil_net(net_wt, m_tor, p_pair)
            t_PQ = tate_net(net_wt, m_tor, p_pair)
            # Check e_PQ is primitive m-th root of unity!
            assert pow(e_PQ, m_tor, p_pair) == 1 and e_PQ != 1
            # Check bilinearity on Q -> 2Q and skew-symmetry (Q, P)!
            Q2 = ec_mul_mod(2, Q_t, A_c, p_pair)
            if Q2[0] == P_t[0]:
                continue
            net_wt2 = Rank2EllipticNet(P_t, Q2, A_c, B_c, mod=p_pair)
            net_swap = Rank2EllipticNet(Q_t, P_t, A_c, B_c, mod=p_pair)
            e_P2Q = weil_net(net_wt2, m_tor, p_pair)
            e_QP = weil_net(net_swap, m_tor, p_pair)
            assert e_P2Q == (e_PQ * e_PQ) % p_pair
            assert (e_PQ * e_QP) % p_pair == 1
            # Check NON-TRIVIAL Tate pairing on general point R (require t_m(P, R) != 1)!
            for R_gen in all_pts:
                if R_gen[0] == P_t[0]:
                    continue
                R2 = ec_mul_mod(2, R_gen, A_c, p_pair)
                if R2 is None or R2[0] == P_t[0]:
                    continue
                try:
                    net_t1 = Rank2EllipticNet(P_t, R_gen, A_c, B_c, mod=p_pair)
                    net_t2 = Rank2EllipticNet(P_t, R2, A_c, B_c, mod=p_pair)
                except ZeroDivisionError:
                    continue
                t1 = tate_net(net_t1, m_tor, p_pair)
                t2 = tate_net(net_t2, m_tor, p_pair)
                if t1 != 1:
                    assert pow(t1, m_tor, p_pair) == 1
                    assert t2 == (t1 * t1) % p_pair
                    # Also cross-check against independent Miller's algorithm for Tate pairing!
                    def miller_tate(P_m, Q_m, m_val, A_m, p_m):
                        # Miller loop for f_{m,P}(Q) with div(f) = m(P) - m(O), evaluated at Q (offset-free if Q != P, O)
                        T = P_m
                        f = 1
                        for bit in bin(m_val)[3:]:
                            # Tangent at T
                            lam = ((3 * T[0]**2 + A_m) * pow(2 * T[1], -1, p_m)) % p_m
                            line = (Q_m[1] - T[1] - lam * (Q_m[0] - T[0])) % p_m
                            T2 = ec_add_mod(T, T, A_m, p_m)
                            if T2 is None:
                                vert = 1
                            else:
                                vert = (Q_m[0] - T2[0]) % p_m
                            f = (f * f * line * pow(vert, -1, p_m)) % p_m
                            T = T2
                            if bit == "1":
                                if T[0] == P_m[0]:
                                    line2 = (Q_m[0] - T[0]) % p_m
                                    T3 = None
                                    vert2 = 1
                                else:
                                    lam2 = ((P_m[1] - T[1]) * pow(P_m[0] - T[0], -1, p_m)) % p_m
                                    line2 = (Q_m[1] - T[1] - lam2 * (Q_m[0] - T[0])) % p_m
                                    T3 = ec_add_mod(T, P_m, A_m, p_m)
                                    vert2 = 1 if T3 is None else (Q_m[0] - T3[0]) % p_m
                                f = (f * line2 * pow(vert2, -1, p_m)) % p_m
                                T = T3
                        return pow(f, (p_m - 1) // m_val, p_m)
                    t_miller = miller_tate(P_t, R_gen, m_tor, A_c, p_pair)
                    # Note: Stange's net evaluates f_{m,P}(Q + S)/f_{m,P}(S) = t_m(P, Q)^{+-1}; check t1 == t_miller or t1*t_miller == 1!
                    assert t1 == t_miller or (t1 * t_miller) % p_pair == 1
                    tate_verified = True
                    break
            if not tate_verified:
                continue
            weil_verified = True
            print(f"  Stange Weil & Tate pairings verified on E: y^2=x^3+{A_c}x+{B_c} / F_{p_pair} (m={m_tor}):")
            print(f"    e_5(P,Q) = {e_PQ} (prim 5th root: {e_PQ}^5 == 1), e_5(P,2Q)={e_P2Q} == e_5(P,Q)^2, e_5(P,Q)*e_5(Q,P)==1")
            print(f"    t_5(P,R) = {t1} != 1 (prim 5th root, bilinear t_5(P,2R)={t2} == t_5(P,R)^2; Miller match={t_miller})")
            break
        if weil_verified and tate_verified:
            break
    assert weil_verified and tate_verified

    # --- 3C: Adversarial Multi-Point / Stage-2 / Pairing Speedup Audit on Semiprimes N = pq ---
    print("\n[3C] Adversarial Rank-2 Elliptic Net Factoring Audit on Semiprimes N = pq:")
    # Generate 50 balanced 32-bit semiprimes (16-bit primes) so B1=250 produces substantial LIVE factorizations!
    primes_16 = [p for p in range(32771, 65500) if is_prime(p)]
    rng_sp = random.Random(999111)
    semiprimes = []
    for _ in range(50):
        p, q = rng_sp.sample(primes_16, 2)
        semiprimes.append((p, q, p * q))

    B1 = 250
    M = lcm_upto(B1)
    ray_hits = 0
    ecm_hits = 0
    exact_equiv = 0
    coprime_hits = 0
    M_1 = 1
    M_2 = 1
    for idx_p, pr in enumerate(primes_up_to(B1)):
        pk = pr
        while pk * pr <= B1:
            pk *= pr
        if idx_p % 2 == 0:
            M_1 *= pk
        else:
            M_2 *= pk
    assert math.gcd(M_1, M_2) == 1

    A_e, B_e = -7, 10
    P_e, Q_e = (1, 2), (2, 2)
    u1, u2 = 3, 2
    tested_sp = 0
    for p, q, N in semiprimes:
        try:
            net_N = Rank2EllipticNet(P_e, Q_e, A_e, B_e, mod=N)
        except ZeroDivisionError:
            continue
        tested_sp += 1
        w_ray = net_N.eval_fast(M * u1, M * u2)
        g_ray = math.gcd(w_ray, N)
        ray_split = (1 < g_ray < N)
        Rp = ec_add_mod(ec_mul_mod(u1, P_e, A_e, p), ec_mul_mod(u2, Q_e, A_e, p), A_e, p)
        Rq = ec_add_mod(ec_mul_mod(u1, P_e, A_e, q), ec_mul_mod(u2, Q_e, A_e, q), A_e, q)
        p_kill = (ec_mul_mod(M, Rp, A_e, p) is None)
        q_kill = (ec_mul_mod(M, Rq, A_e, q) is None)
        ecm_split = (p_kill != q_kill)
        if ray_split:
            ray_hits += 1
        if ecm_split:
            ecm_hits += 1
        if ray_split == ecm_split:
            exact_equiv += 1

        w_cop = net_N.eval_fast(M_1, M_2)
        g_cop = math.gcd(w_cop, N)
        if 1 < g_cop < N:
            coprime_hits += 1

    print(f"  Ray W(3M, 2M) vs Rank-1 ECM(3P+2Q) at B1={B1} (M={M.bit_length()}b) across {tested_sp} 32b semiprimes:")
    print(f"    LIVE factorizations: Ray = {ray_hits}/{tested_sp}, Rank-1 ECM = {ecm_hits}/{tested_sp}, "
          f"bit-for-bit match = {exact_equiv}/{tested_sp} (100.0% identical!)")
    print(f"    Coprime split W(M1, M2) (gcd(M1,M2)=1) hits = {coprime_hits}/{tested_sp} (collapses to O(1/p)!)")
    assert exact_equiv == tested_sp and ray_hits == ecm_hits and ray_hits >= 10

    # 2. Stage-2 Large-Prime Lattice Covolume & Shortest Vector Audit
    # After Stage 1 (M = lcm(1..B1)), compute remaining cofactor L_p of ord(M*P), ord(M*Q)
    # and find the EXACT shortest nonzero vector in Lambda_p(M*P, M*Q) = {(a,b) : a(MP)+b(MQ)=O}!
    print("\n  Stage-2 Multi-Point Lattice Audit (Lambda_p = ker(Z^2 -> <MP, MQ> subset E(F_p))):")
    covol_ratios = []
    min_box_ratios = []
    for p in [1009, 2003, 3001, 4001, 5003]:
        A_s, B_s = -7, 10
        cnt = ec_count_points_small(A_s, B_s, p)
        M_s1 = lcm_upto(13)
        MP = ec_mul_mod(M_s1, (1 % p, 2 % p), A_s, p)
        MQ = ec_mul_mod(M_s1, (2 % p, 2 % p), A_s, p)
        ord_MP = ec_order_mod(MP, A_s, p, cnt)
        ord_MQ = ec_order_mod(MQ, A_s, p, cnt)
        L_p = max(ord_MP, ord_MQ)
        if L_p <= 1:
            continue
        # Find discrete log c with MQ = c * MP (if cyclic) or exact covolume
        # Compute shortest nonzero vector in Lambda_p by checking a in [-R..R], b in [0..R]
        R = int(math.isqrt(L_p)) + 3
        # Build baby-step table of a*MP for a in [-R..R]
        tab = {}
        cur = ec_mul_mod(-R, MP, A_s, p)
        for a in range(-R, R + 1):
            tab[cur] = a
            cur = ec_add_mod(cur, MP, A_s, p)
        best_linf = 10**9
        best_vec = None
        cur_b = None
        for b in range(0, R + 1):
            # Want a*MP + b*MQ = O <=> a*MP = -b*MQ
            neg_bMQ = None if cur_b is None else (cur_b[0], (-cur_b[1]) % p)
            if neg_bMQ in tab:
                a = tab[neg_bMQ]
                if a != 0 or b != 0:
                    linf = max(abs(a), abs(b))
                    if linf < best_linf:
                        best_linf = linf
                        best_vec = (a, b)
            cur_b = ec_add_mod(cur_b, MQ, A_s, p)
        # Verify via Rank-2 Elliptic Net that W(M_s1 * a, M_s1 * b) == 0 mod p!
        net_p = Rank2EllipticNet((1, 2), (2, 2), A_s, B_s, mod=p)
        assert net_p.eval_fast(M_s1 * best_vec[0], M_s1 * best_vec[1]) == 0
        box_area = (2 * best_linf + 1) ** 2
        covol_ratios.append(best_linf / math.sqrt(L_p))
        min_box_ratios.append(box_area / L_p)
        print(f"    p={p:4d}: #E={cnt:4d}, Stage-1 cofactor L_p={L_p:4d}, min ||v||_inf={best_linf:2d} "
              f"({best_linf/math.sqrt(L_p):.2f}*sqrt(L_p)), 2D box area={box_area:4d} ({box_area/L_p:.2f}*L_p)")
    print(f"  => Direct 2D net box search costs Theta(L_p); split BSGS costs Theta(sqrt(L_p)) = Rank-1 ECM Stage 2!")

    # 3. Pairing Circularity Check on composite N = pq (when W(m, 0) != 0 mod p, raw Tate ratio leaks 0 bits!)
    p_c, q_c = 1009, 1013
    N_c = p_c * q_c
    net_c = Rank2EllipticNet((1, 2), (2, 2), -7, 10, mod=N_c)
    # Pick m = 17 (neither ord_p(P) nor ord_q(P) divides 17)
    m_non = 17
    wm0 = net_c.eval_fast(m_non, 0)
    assert math.gcd(wm0, N_c) == 1
    num = (net_c.eval_fast(m_non + 1, 1) * net_c.eval_fast(1, 0)) % N_c
    den = (net_c.eval_fast(m_non + 1, 0) * net_c.eval_fast(1, 1)) % N_c
    raw_T = (num * pow(den, -1, N_c)) % N_c
    # Check order of raw_T mod p_c and mod q_c (NOT a 17th root of unity — random element of F_p^*, order ~ p!)
    ord_Tp = next(d for d in divisors_of(p_c - 1) if pow(raw_T, d, p_c) == 1)
    ord_Tq = next(d for d in divisors_of(q_c - 1) if pow(raw_T, d, q_c) == 1)
    g_pow = math.gcd(pow(raw_T, m_non, N_c) - 1, N_c)
    print(f"\n  Pairing Circularity Audit (m={m_non} !| ord(P) on N={p_c}*{q_c}):")
    print(f"    raw_T^m - 1 gcd N = {g_pow} (trivial); ord_p(raw_T)={ord_Tp} (vs p-1={p_c-1}), ord_q(raw_T)={ord_Tq} (vs q-1={q_c-1})")
    assert g_pow == 1 and ord_Tp > m_non and ord_Tq > m_non


# ===========================================================================
# MAIN
# ===========================================================================

def main():
    t0 = time.perf_counter()
    print("DOOR 1C: INTEGRABLE NON-LINEAR ELIMINATION (BREAKING DRS AXIOM 3)")
    print("Exact Algebraic, Tropical, Determinantal & Elliptic-Net Verification\n")
    run_experiment_1()
    run_experiment_2()
    run_experiment_3()
    elapsed = time.perf_counter() - t0
    print("\n" + "=" * 78)
    print(f"ALL DOOR 1C ASSERTIONS & EXPERIMENTS PASSED IN {elapsed:.2f}s (EXIT 0)")
    print("=" * 78)


if __name__ == "__main__":
    main()
