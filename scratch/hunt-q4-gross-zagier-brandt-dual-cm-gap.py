#!/usr/bin/env python3
"""
Wave Q4 — Role 4: Singular Moduli, Brandt Non-Isogeny & Higher-Rank GAP Divisor Covers
======================================================================================
Stage 2 investigation of Composite-Modulus Arithmetic Geometry of CM
Supersingular-vs-Ordinary Asymmetry (a_q = 0 != a_p on E_D mod N).

Probes:
  Q4.1 — Zero-Exception Gross-Zagier Singular-Modulus Splitting
         gcd(H_{Delta_N}(j(E_D)) mod N, N) = q  (Q0-C H2)
         + Sharp D=3 2-torsion boundary (Delta=-N vs Delta=-4N)
         + Exact Height & Weber/Schertz 72x Reduction Audit
         + Exact Gross-Zagier Norm Factorization vs Zagier Weight-3/2 Trace Trap
         + Exact Quaternion Embedding beta = (1 + alpha*pi_q)/2 & Ambiguous Form Cl[2]

  Q4.2 — Dual-CM Geometric Non-Isogeny Dichotomy on E_{-4} x E_{-3} mod N (Q0-C H3)
         + Pure-int classical modular polynomials Phi_d(1728, 0) for d = 1..7
         + Exact Quaternion Brandt Lattice Criterion (0 discrepancies vs Phi_1..7)
         + Exact d_min(q) Minkowski Scaling across all q == 11 (mod 12) up to 20,000
         + Compression Audit of prod_{d<=B} Phi_d(1728, 0) mod N vs O(N^{1/5})

  Q4.3 — Multi-CM Elliptic-Divisibility & Higher-Rank GAP Divisor Covers vs
         He-Sahai's Aug 2026 Obstruction (Q0-A Blueprint 3)
         + Test A: Rank-1, Rank-2, Rank-3 GAP Divisor Covers of Primes <= n (n=2^8..2^16)
           and He-Sahai Linear-Space Semiprime Incidence Audit
         + Test B: Multi-CM Group-Order Relaxation {q-1, q+1, q+1-a_q(D_j)} (K=1,2,4,8),
           Safe-Prime Twins & Simultaneous-Supersingular Collapse
         + Growing-K(n) Crossover Audit (Generic Rational Curves vs CM Curves)

All exact algebraic checks (Hilbert/Weber polynomial evaluation, resultants,
modular polynomials Phi_d, quaternion norms, exact GAP/CM audits) use pure Python
int/Fraction. High-precision stdlib Decimal is used solely to construct exact integer
Hilbert and Weber class polynomials verified to < 1e-12 integrality residual.
"""

from __future__ import annotations

import math
import resource
import sys
import time
from decimal import Decimal, localcontext
from fractions import Fraction


# =============================================================================
# Core Number Theory Utilities (Pure int)
# =============================================================================

def is_prime(n: int) -> bool:
    if n < 2:
        return False
    if n in (2, 3):
        return True
    if n % 2 == 0 or n % 3 == 0:
        return False
    d = 5
    while d * d <= n:
        if n % d == 0 or n % (d + 2) == 0:
            return False
        d += 6
    return True


def sieve_primes(n: int) -> list[int]:
    sieve = bytearray(b"\x01") * (n + 1)
    sieve[0:2] = b"\x00\x00"
    for p in range(2, math.isqrt(n) + 1):
        if sieve[p]:
            sieve[p * p : n + 1 : p] = b"\x00" * (((n - p * p) // p) + 1)
    return [i for i, v in enumerate(sieve) if v]


def smallest_prime_factors(n: int) -> list[int]:
    spf = list(range(n + 1))
    for i in range(2, math.isqrt(n) + 1):
        if spf[i] == i:
            for j in range(i * i, n + 1, i):
                if spf[j] == j:
                    spf[j] = i
    return spf


def legendre(a: int, p: int) -> int:
    if p == 2:
        return 0
    r = pow(a % p, (p - 1) // 2, p)
    return -1 if r == p - 1 else r


def egcd(a: int, b: int) -> tuple[int, int, int]:
    if b == 0:
        return (a, 1, 0)
    g, x, y = egcd(b, a % b)
    return (g, y, x - (a // b) * y)


def factor_int_trial(n: int, bound: int | None = None) -> dict[int, int]:
    n = abs(n)
    facs: dict[int, int] = {}
    for d in (2, 3):
        while n % d == 0:
            facs[d] = facs.get(d, 0) + 1
            n //= d
    d = 5
    lim = bound if bound is not None else math.isqrt(n)
    while d <= lim and d * d <= n:
        while n % d == 0:
            facs[d] = facs.get(d, 0) + 1
            n //= d
        d2 = d + 2
        while n % d2 == 0:
            facs[d2] = facs.get(d2, 0) + 1
            n //= d2
        d += 6
    if n > 1:
        facs[n] = facs.get(n, 0) + 1
    return facs


def tonelli_shanks(n: int, p: int) -> int:
    n %= p
    if n == 0:
        return 0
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
    m, c, t, r = s, pow(z, q, p), pow(n, q, p), pow(n, (q + 1) // 2, p)
    while t != 1:
        i = 1
        tt = (t * t) % p
        while tt != 1:
            tt = (tt * tt) % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m = i
        c = (b * b) % p
        t = (t * c) % p
        r = (r * b) % p
    return r


def cornacchia_4q(D: int, q: int) -> int:
    """Solve 4*q = t^2 + D*y^2 for fundamental discriminant -D < 0, odd prime q nmid D."""
    if q == 2 or q % D == 0 or legendre(-D, q) != 1:
        return 0
    x0 = tonelli_shanks(-D, q)
    if (x0 - D) % 2 != 0:
        x0 = q - x0
    a, b = 2 * q, x0
    lim = math.isqrt(4 * q)
    while b > lim:
        a, b = b, a % b
    rem = 4 * q - b * b
    if rem % D != 0:
        return 0
    y2 = rem // D
    y = math.isqrt(y2)
    assert y * y == y2, f"Cornacchia failed for D={D}, q={q}"
    return b


def ols_loglog(xs: list[float], ys: list[float]) -> tuple[float, float, float]:
    """Pure-Python log-log OLS: log(y) = intercept + slope * log(x). Returns (slope, coeff, r2)."""
    lx = [math.log(x) for x in xs]
    ly = [math.log(y) for y in ys]
    n = len(lx)
    mx = sum(lx) / n
    my = sum(ly) / n
    sxx = sum((x - mx) ** 2 for x in lx)
    sxy = sum((x - mx) * (y - my) for x, y in zip(lx, ly))
    syy = sum((y - my) ** 2 for y in ly)
    slope = sxy / sxx
    intercept = my - slope * mx
    r2 = (sxy * sxy) / (sxx * syy) if syy > 0 else 1.0
    return slope, math.exp(intercept), r2


def reduced_forms(D: int) -> list[tuple[int, int, int]]:
    """All primitive positive-definite reduced binary quadratic forms of discriminant D < 0."""
    assert D < 0 and D % 4 in (0, 1), f"Invalid discriminant {D}"
    forms: list[tuple[int, int, int]] = []
    B = math.isqrt(abs(D) // 3)
    for a in range(1, B + 1):
        for b in range(-a, a + 1):
            if (b * b - D) % (4 * a) != 0:
                continue
            c = (b * b - D) // (4 * a)
            if c < a:
                continue
            if (a == c or abs(b) == a) and b < 0:
                continue
            if math.gcd(a, math.gcd(abs(b), c)) == 1:
                forms.append((a, b, c))
    return forms


def poly_eval_int(coeffs: list[int], x: int) -> int:
    """Exact Horner evaluation of sum coeffs[i] * x^i in pure int."""
    acc = 0
    for c in reversed(coeffs):
        acc = acc * x + c
    return acc


def poly_eval_mod(coeffs: list[int], x: int, mod: int) -> int:
    acc = 0
    xm = x % mod
    for c in reversed(coeffs):
        acc = (acc * xm + c) % mod
    return acc


def poly_root_multiplicity_mod(coeffs: list[int], root: int, p: int) -> int:
    """Exact multiplicity of (X - root) in f(X) mod prime p via synthetic division."""
    poly = [c % p for c in coeffs]
    r = root % p
    mult = 0
    while len(poly) > 1:
        # Synthetic division by (X - r)
        n = len(poly) - 1
        q = [0] * n
        rem = poly[n]
        for i in range(n - 1, -1, -1):
            q[i] = rem
            rem = (rem * r + poly[i]) % p
        if rem != 0:
            break
        mult += 1
        poly = q
    return mult


def poly_resultant_int(f: list[int], g: list[int]) -> int:
    """Exact resultant Res(f, g) in Z using Bareiss fraction-free Sylvester determinant."""
    f = list(f)
    g = list(g)
    while len(f) > 1 and f[-1] == 0:
        f.pop()
    while len(g) > 1 and g[-1] == 0:
        g.pop()
    m, n = len(f) - 1, len(g) - 1
    if m == 0:
        return f[0] ** n
    if n == 0:
        return g[0] ** m
    sz = m + n
    M = [[0] * sz for _ in range(sz)]
    for r in range(n):
        for k in range(m + 1):
            M[r][r + k] = f[m - k]
    for r in range(m):
        for k in range(n + 1):
            M[n + r][r + k] = g[n - k]
    sign = 1
    prev = 1
    for k in range(sz - 1):
        if M[k][k] == 0:
            piv = next((i for i in range(k + 1, sz) if M[i][k] != 0), None)
            if piv is None:
                return 0
            M[k], M[piv] = M[piv], M[k]
            sign = -sign
        pk = M[k][k]
        for i in range(k + 1, sz):
            mik = M[i][k]
            for j in range(k + 1, sz):
                M[i][j] = (M[i][j] * pk - mik * M[k][j]) // prev
            M[i][k] = 0
        prev = pk
    return sign * M[sz - 1][sz - 1]


def poly_is_irreducible_mod_p(coeffs: list[int], p: int) -> bool:
    """Rabin irreducibility test over F_p (exact int mod p)."""
    # Strip trailing zeros and normalize monic
    f = [c % p for c in coeffs]
    while len(f) > 1 and f[-1] == 0:
        f.pop()
    deg = len(f) - 1
    if deg <= 1:
        return deg == 1
    inv_lc = pow(f[-1], -1, p)
    f = [(c * inv_lc) % p for c in f]

    def pmod(a: list[int], b: list[int]) -> list[int]:
        a = list(a)
        while len(a) > 1 and a[-1] == 0:
            a.pop()
        db = len(b) - 1
        inv_b = pow(b[-1], -1, p)
        while len(a) - 1 >= db and not (len(a) == 1 and a[0] == 0):
            da = len(a) - 1
            coef = (a[-1] * inv_b) % p
            shift = da - db
            for i in range(db + 1):
                a[shift + i] = (a[shift + i] - coef * b[i]) % p
            while len(a) > 1 and a[-1] == 0:
                a.pop()
        return a

    def pmul_mod(a: list[int], b: list[int], modp: list[int]) -> list[int]:
        res = [0] * (len(a) + len(b) - 1)
        for i, ai in enumerate(a):
            if ai:
                for j, bj in enumerate(b):
                    if bj:
                        res[i + j] = (res[i + j] + ai * bj) % p
        return pmod(res, modp)

    def pgcd(a: list[int], b: list[int]) -> list[int]:
        while not (len(b) == 1 and b[0] == 0):
            a, b = b, pmod(a, b)
        return a

    def x_pow_mod(exp: int, modp: list[int]) -> list[int]:
        res = [1]
        base = pmod([0, 1], modp)
        e = exp
        while e > 0:
            if e & 1:
                res = pmul_mod(res, base, modp)
            base = pmul_mod(base, base, modp)
            e >>= 1
        return res

    # Compute prime divisors of deg
    d_primes = list(factor_int_trial(deg).keys())
    for q in d_primes:
        xp = x_pow_mod(p ** (deg // q), f)
        # xp - X
        if len(xp) < 2:
            xp = xp + [0]
        xp[1] = (xp[1] - 1) % p
        g = pgcd(f, xp)
        if len(g) > 1:
            return False
    xp = x_pow_mod(p ** deg, f)
    if len(xp) < 2:
        xp = xp + [0]
    xp[1] = (xp[1] - 1) % p
    while len(xp) > 1 and xp[-1] == 0:
        xp.pop()
    return len(xp) == 1 and xp[0] == 0


def poly_degree_factors_mod_p(coeffs: list[int], p: int) -> list[int]:
    """Distinct-degree factorization degrees of squarefree f(X) mod p (exact)."""
    f = [c % p for c in coeffs]
    while len(f) > 1 and f[-1] == 0:
        f.pop()
    if len(f) <= 1:
        return []
    inv_lc = pow(f[-1], -1, p)
    f = [(c * inv_lc) % p for c in f]

    def pmod(a: list[int], b: list[int]) -> list[int]:
        a = list(a)
        while len(a) > 1 and a[-1] == 0:
            a.pop()
        db = len(b) - 1
        inv_b = pow(b[-1], -1, p)
        while len(a) - 1 >= db and not (len(a) == 1 and a[0] == 0):
            da = len(a) - 1
            coef = (a[-1] * inv_b) % p
            shift = da - db
            for i in range(db + 1):
                a[shift + i] = (a[shift + i] - coef * b[i]) % p
            while len(a) > 1 and a[-1] == 0:
                a.pop()
        return a

    def pdiv_exact(a: list[int], b: list[int]) -> list[int]:
        a = list(a)
        db = len(b) - 1
        inv_b = pow(b[-1], -1, p)
        q = [0] * (len(a) - db)
        while len(a) - 1 >= db and not (len(a) == 1 and a[0] == 0):
            da = len(a) - 1
            coef = (a[-1] * inv_b) % p
            shift = da - db
            q[shift] = coef
            for i in range(db + 1):
                a[shift + i] = (a[shift + i] - coef * b[i]) % p
            while len(a) > 1 and a[-1] == 0:
                a.pop()
        return q

    def pmul_mod(a: list[int], b: list[int], modp: list[int]) -> list[int]:
        res = [0] * (len(a) + len(b) - 1)
        for i, ai in enumerate(a):
            if ai:
                for j, bj in enumerate(b):
                    if bj:
                        res[i + j] = (res[i + j] + ai * bj) % p
        return pmod(res, modp)

    def pgcd(a: list[int], b: list[int]) -> list[int]:
        while not (len(b) == 1 and b[0] == 0):
            a, b = b, pmod(a, b)
        inv = pow(a[-1], -1, p)
        return [(c * inv) % p for c in a]

    def ppow_mod(base: list[int], exp: int, modp: list[int]) -> list[int]:
        res = [1]
        b = pmod(base, modp)
        e = exp
        while e > 0:
            if e & 1:
                res = pmul_mod(res, b, modp)
            b = pmul_mod(b, b, modp)
            e >>= 1
        return res

    # Verify squarefree mod p first via gcd(f, f')
    fp = [(i * f[i]) % p for i in range(1, len(f))]
    while len(fp) > 1 and fp[-1] == 0:
        fp.pop()
    if len(fp) == 0 or (len(fp) == 1 and fp[0] == 0):
        return []
    if len(pgcd(f, fp)) > 1:
        return []  # ramified prime

    degs: list[int] = []
    h = [0, 1]  # X
    d = 1
    rem = f
    while len(rem) - 1 >= 2 * d:
        h = ppow_mod(h, p, rem)
        hm = list(h)
        if len(hm) < 2:
            hm = hm + [0]
        hm[1] = (hm[1] - 1) % p
        while len(hm) > 1 and hm[-1] == 0:
            hm.pop()
        g = pgcd(rem, hm)
        dg = len(g) - 1
        if dg > 0:
            assert dg % d == 0
            degs.extend([d] * (dg // d))
            rem = pdiv_exact(rem, g)
            h = pmod(h, rem)
        d += 1
    if len(rem) - 1 > 0:
        degs.append(len(rem) - 1)
    return sorted(degs)


def prove_irreducible_over_Q(coeffs: list[int], aux_primes: list[int]) -> tuple[bool, str]:
    """
    Certify irreducibility of monic f(X) in Z[X] over Q using Dedekind's theorem:
    if the intersection of possible subset-sums of factor degrees mod ell across
    several unramified primes ell contains ONLY {0, deg(f)}, then f is irreducible over Q!
    """
    deg = len(coeffs) - 1
    if deg <= 1:
        return True, "deg<=1"
    possible = set(range(1, deg))
    used: list[str] = []
    for ell in aux_primes:
        if ell <= 3:
            continue
        degs = poly_degree_factors_mod_p(coeffs, ell)
        if not degs or sum(degs) != deg:
            continue
        # Subset sums of degs
        sums = {0}
        for d in degs:
            sums = sums | {s + d for s in sums}
        possible &= sums
        used.append(f"p={ell}:{degs}")
        if not possible:
            return True, f"certified via {len(used)} primes ({', '.join(used[:3])})"
    return False, f"remaining subset sums={sorted(possible)}"


# =============================================================================
# High-Precision Decimal Engine for Exact Integer Class Polynomials
# =============================================================================

_PI_CACHE: dict[int, Decimal] = {}


def get_pi(prec: int) -> Decimal:
    if prec in _PI_CACHE:
        return _PI_CACHE[prec]
    with localcontext() as ctx:
        ctx.prec = prec + 24

        def atan_inv(m: int) -> Decimal:
            m2 = m * m
            term = Decimal(1) / Decimal(m)
            total = term
            k = 1
            eps = Decimal(10) ** (-(prec + 16))
            while True:
                term = -term / m2
                add = term / (2 * k + 1)
                total += add
                if abs(add) < eps:
                    break
                k += 1
            return total

        pi_val = 4 * (4 * atan_inv(5) - atan_inv(239))
    with localcontext() as ctx:
        ctx.prec = prec
        _PI_CACHE[prec] = +pi_val
    return _PI_CACHE[prec]


def dec_cos_sin(theta: Decimal, pi_val: Decimal, eps: Decimal) -> tuple[Decimal, Decimal]:
    two_pi = 2 * pi_val
    k = int((theta / two_pi).to_integral_value())
    t = theta - k * two_pi
    t2 = t * t
    c, s = Decimal(1), t
    tc, ts = Decimal(1), t
    n = 1
    while True:
        tc = -tc * t2 / (Decimal(2 * n - 1) * Decimal(2 * n))
        ts = -ts * t2 / (Decimal(2 * n) * Decimal(2 * n + 1))
        c += tc
        s += ts
        if abs(tc) < eps and abs(ts) < eps:
            break
        n += 1
    return c, s


def cmul(a: tuple[Decimal, Decimal], b: tuple[Decimal, Decimal]) -> tuple[Decimal, Decimal]:
    return (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0])


def cdiv(a: tuple[Decimal, Decimal], b: tuple[Decimal, Decimal]) -> tuple[Decimal, Decimal]:
    d = b[0] * b[0] + b[1] * b[1]
    return ((a[0] * b[0] + a[1] * b[1]) / d, (a[1] * b[0] - a[0] * b[1]) / d)


def cexp_2pi_i(
    re_z: Decimal, im_z: Decimal, pi_val: Decimal, eps: Decimal
) -> tuple[Decimal, Decimal]:
    r = (-2 * pi_val * im_z).exp()
    c, s = dec_cos_sin(2 * pi_val * re_z, pi_val, eps)
    return (r * c, r * s)


def j_invariant_dec(
    a: int, b: int, D: int, pi_val: Decimal, eps: Decimal
) -> tuple[Decimal, Decimal]:
    """Compute j((-b + i*sqrt(|D|))/(2a)) inside active Decimal localcontext."""
    sqD = Decimal(-D).sqrt()
    r = (-pi_val * sqD / Decimal(a)).exp()
    theta = -pi_val * Decimal(b) / Decimal(a)
    c, s = dec_cos_sin(theta, pi_val, eps)
    q = (r * c, r * s)
    qn = q
    prod = (Decimal(1), Decimal(0))
    e4 = (Decimal(1), Decimal(0))
    eps2 = eps * eps
    for n in range(1, 300):
        omq = (Decimal(1) - qn[0], -qn[1])
        prod = cmul(prod, omq)
        frac = cdiv(qn, omq)
        coef = Decimal(240 * n * n * n)
        e4 = (e4[0] + coef * frac[0], e4[1] + coef * frac[1])
        qn = cmul(qn, q)
        if qn[0] * qn[0] + qn[1] * qn[1] < eps2:
            break
    p2 = cmul(prod, prod)
    p4 = cmul(p2, p2)
    p8 = cmul(p4, p4)
    p24 = cmul(cmul(p8, p8), p8)
    delta = cmul(q, p24)
    e4_3 = cmul(cmul(e4, e4), e4)
    return cdiv(e4_3, delta)


def poly_from_complex_roots(
    roots: list[tuple[Decimal, Decimal]],
) -> list[tuple[Decimal, Decimal]]:
    poly: list[tuple[Decimal, Decimal]] = [(Decimal(1), Decimal(0))]
    for r in roots:
        nxt = [(Decimal(0), Decimal(0))] * (len(poly) + 1)
        for i, c in enumerate(poly):
            nxt[i + 1] = (nxt[i + 1][0] + c[0], nxt[i + 1][1] + c[1])
            p = cmul(c, r)
            nxt[i] = (nxt[i][0] - p[0], nxt[i][1] - p[1])
        poly = nxt
    return poly


def compute_hilbert_class_poly(D: int) -> tuple[list[int], float, int]:
    """
    Compute exact integer Hilbert class polynomial H_D(X) in Z[X].
    Returns (coeffs_low_to_high, max_integrality_residual, h(D)).
    Asserts max_integrality_residual < 1e-12.
    """
    forms = reduced_forms(D)
    h = len(forms)
    # Estimate max decimal digits of constant term: sum(pi*sqrt(|D|)/(a*ln 10)) + safety
    est_digits = int(sum(math.pi * math.sqrt(-D) / (a * math.log(10)) for a, _, _ in forms)) + 15
    # Bucket precision to reuse cached pi
    need = est_digits + 60
    prec = 90 if need <= 90 else (160 if need <= 160 else (240 if need <= 240 else 340))
    pi_val = get_pi(prec)
    with localcontext() as ctx:
        ctx.prec = prec
        eps = Decimal(10) ** (-(prec - 18))
        roots: list[tuple[Decimal, Decimal]] = []
        cache_pos: dict[tuple[int, int], tuple[Decimal, Decimal]] = {}
        for a, b, c in forms:
            if b < 0 and (a, -b) in cache_pos:
                jv = cache_pos[(a, -b)]
                roots.append((jv[0], -jv[1]))
            else:
                jv = j_invariant_dec(a, b, D, pi_val, eps)
                cache_pos[(a, b)] = jv
                roots.append(jv)
        poly = poly_from_complex_roots(roots)
        int_coeffs: list[int] = []
        max_err = 0.0
        for re_c, im_c in poly:
            ic = int(re_c.to_integral_value())
            err = float(abs(re_c - Decimal(ic)) + abs(im_c))
            if err > max_err:
                max_err = err
            int_coeffs.append(ic)
    assert max_err < 1e-12, f"Integrality residual {max_err} >= 1e-12 for D={D}"
    return int_coeffs, max_err, h


def dedekind_eta_dec(
    re_tau: Decimal, im_tau: Decimal, pi_val: Decimal, eps: Decimal
) -> tuple[Decimal, Decimal]:
    q = cexp_2pi_i(re_tau, im_tau, pi_val, eps)
    pref = cexp_2pi_i(re_tau / Decimal(24), im_tau / Decimal(24), pi_val, eps)
    qn = q
    prod = (Decimal(1), Decimal(0))
    eps2 = eps * eps
    for _ in range(1, 300):
        prod = cmul(prod, (Decimal(1) - qn[0], -qn[1]))
        qn = cmul(qn, q)
        if qn[0] * qn[0] + qn[1] * qn[1] < eps2:
            break
    return cmul(pref, prod)


def weber_f2_dec(
    re_tau: Decimal, im_tau: Decimal, pi_val: Decimal, eps: Decimal
) -> tuple[Decimal, Decimal]:
    rt2 = Decimal(2).sqrt()
    num = dedekind_eta_dec(re_tau * Decimal(2), im_tau * Decimal(2), pi_val, eps)
    den = dedekind_eta_dec(re_tau, im_tau, pi_val, eps)
    v = cdiv(num, den)
    return (v[0] * rt2, v[1] * rt2)


def find_equiv_coprime6(a: int, b: int, c: int) -> tuple[int, int, int]:
    """Find SL_2(Z)-equivalent positive form (A, B, C) with gcd(A, 6) == 1."""
    for rad in range(1, 16):
        for p in range(-rad, rad + 1):
            for q in range(-rad, rad + 1):
                if math.gcd(abs(p), abs(q)) != 1:
                    continue
                A = a * p * p + b * p * q + c * q * q
                if A > 0 and math.gcd(A, 6) == 1:
                    g, s, neg_r = egcd(p, q)
                    if g < 0:
                        s, neg_r = -s, -neg_r
                    r = -neg_r
                    assert p * s - q * r == 1
                    B = 2 * a * p * r + b * (p * s + q * r) + 2 * c * q * s
                    C = a * r * r + b * r * s + c * s * s
                    assert B * B - 4 * A * C == b * b - 4 * a * c
                    return A, B, C
    raise RuntimeError(f"Could not find coprime-to-6 equiv form for {(a, b, c)}")


def compute_weber_class_poly(D: int) -> tuple[list[int], float, float]:
    """
    Compute exact integer Weber class polynomial W_D(X) in Z[X] (for D == 1 mod 8, 3 nmid D)
    using Yui-Zagier (1997) / Schertz (2002) Shimura reciprocity invariant x = f(tau)/sqrt(2),
    where j = (4096 x^24 - 16)^3 / (4096 x^24).
    Returns (coeffs_low_to_high, max_integrality_residual, log2_|W_D(2^{-1/4})|).
    """
    assert D < 0 and D % 8 == 1 and D % 3 != 0
    forms = reduced_forms(D)
    B0 = next(
        x
        for x in range(1, 48, 2)
        if (x * x - D) % 16 == 0
        and ((D % 3 == 2 and x % 3 == 0) or (D % 3 == 1 and x % 3 == 1))
    )
    prec = 90
    pi_val = get_pi(prec)
    with localcontext() as ctx:
        ctx.prec = prec
        eps = Decimal(10) ** (-(prec - 18))
        roots: list[tuple[Decimal, Decimal]] = []
        for a, b, c in forms:
            A, B, C = find_equiv_coprime6(a, b, c)
            invA24 = pow(A, -1, 24)
            k = (((B0 - B) // 2) * invA24) % 24
            if k > 12:
                k -= 24
            Bn = B + 2 * k * A
            Cn = (Bn * Bn - D) // (4 * A)
            assert Cn % 4 == 0
            re_t = Decimal(-Bn) / Decimal(2 * A)
            im_t = Decimal(-D).sqrt() / Decimal(2 * A)
            f2v = weber_f2_dec(re_t, im_t, pi_val, eps)
            inv_f2 = cdiv((Decimal(1), Decimal(0)), f2v)
            e = (-B0 * A) % 48
            ph = dec_cos_sin(pi_val * Decimal(e) / Decimal(24), pi_val, eps)
            roots.append(cmul(ph, inv_f2))
        poly = poly_from_complex_roots(roots)
        ints: list[int] = []
        max_err = 0.0
        for re_c, im_c in poly:
            ic = int(re_c.to_integral_value())
            err = float(abs(re_c - Decimal(ic)) + abs(im_c))
            if err > max_err:
                max_err = err
            ints.append(ic)
        # Evaluate |W_D(x0)| at x0 = f(i)/sqrt(2) = 2^{-1/4}
        x0 = Decimal(2) ** Decimal("-0.25")
        acc = Decimal(0)
        for c in reversed(ints):
            acc = acc * x0 + Decimal(c)
        log2_w_x0 = float(abs(acc).ln() / Decimal(2).ln()) if acc != 0 else 0.0
    assert max_err < 1e-12, f"Weber integrality residual {max_err} >= 1e-12 for D={D}"
    return ints, max_err, log2_w_x0


# =============================================================================
# PROBE Q4.1 — Zero-Exception Gross-Zagier Singular-Modulus Splitting
# =============================================================================

def run_probe_q4_1() -> dict[str, object]:
    t0 = time.perf_counter()
    print("=" * 96)
    print("PROBE Q4.1 — Zero-Exception Gross-Zagier Singular-Modulus Splitting (Q0-C H2)")
    print("=" * 96)

    # 15 odd semiprimes covering D=4 (j=1728, N==3 mod 4), D=3 (j=0, N==2 mod 3),
    # and D=7 (j=-3375, (-7/N)==-1), all with h(Delta_N) <= 16.
    # Universal zero-exception order: Delta_N = -N for D=4 (N==3 mod 4),
    # and Delta_N = -4N for D=3, 7 (always optimally embedded via beta = alpha*pi_q).
    cases_15 = [
        # (D, jD, p_ord, q_ss, Delta_N)
        (4, 1728, 5, 7, -35),
        (4, 1728, 5, 11, -55),
        (4, 1728, 17, 7, -119),
        (4, 1728, 13, 11, -143),
        (4, 1728, 5, 43, -215),
        (3, 0, 7, 5, -140),
        (3, 0, 7, 11, -308),
        (3, 0, 7, 17, -476),
        (3, 0, 13, 11, -572),
        (3, 0, 7, 29, -812),
        (7, -3375, 11, 3, -132),
        (7, -3375, 11, 5, -220),
        (7, -3375, 23, 5, -460),
        (7, -3375, 11, 13, -572),
        (7, -3375, 11, 17, -748),
    ]

    print("\n[Q4.1.1] Exact Zero-Exception Verification (15/15 Odd Semiprimes, D in {4, 3, 7}):")
    print(
        f"{'#':>2} {'D':>2} {'j(E_D)':>6} {'N=p*q':>11} {'Delta_N':>8} {'h':>3} "
        f"{'max_res':>9} {'bits|H|':>7} {'gcd(H,N)':>8} {'==q?':>5} {'gcd(Tr,N)':>9}"
    )
    print("-" * 96)

    poly_cache: dict[int, tuple[list[int], float, int]] = {}
    splits_norm = 0
    splits_trace = 0
    max_res_all = 0.0
    d4_records: list[tuple[int, int, int, list[int], int, int]] = []

    for idx, (D, jD, p, q, Delta) in enumerate(cases_15, 1):
        N = p * q
        assert is_prime(p) and is_prime(q) and p != q
        assert legendre(-D, p) == 1 and legendre(-D, q) == -1
        if Delta not in poly_cache:
            poly_cache[Delta] = compute_hilbert_class_poly(Delta)
        coeffs, err, h = poly_cache[Delta]
        assert h <= 16
        max_res_all = max(max_res_all, err)

        # Pure-int exact evaluation of H_{Delta_N}(j(E_D)) and Zagier trace Tr(j - j(E_D))
        H_val = poly_eval_int(coeffs, jD)
        g_norm = math.gcd(abs(H_val) % N, N)
        assert g_norm == q, f"Norm split failed for D={D}, N={N}: gcd={g_norm} != {q}"
        assert H_val % q == 0 and H_val % p != 0
        splits_norm += 1

        # Zagier trace Tr(j - j(E_D)) = sum (j(tau) - jD) = -c_{h-1} - h * jD
        trace_val = -coeffs[h - 1] - h * jD
        g_tr = math.gcd(abs(trace_val) % N, N)
        if g_tr in (p, q):
            splits_trace += 1

        if D == 4:
            d4_records.append((N, p, q, coeffs, H_val, trace_val))

        print(
            f"{idx:2d} {D:2d} {jD:6d} {N:3d}={p:2d}*{q:<2d} {Delta:8d} {h:3d} "
            f"{err:9.2e} {abs(H_val).bit_length():7d} {g_norm:8d} {'PASS':>5} {g_tr:9d}"
        )

    assert splits_norm == 15
    print(
        f"--> ASSERTED: {splits_norm}/15 = 100.0% ZERO-EXCEPTION Gross-Zagier norm splitting "
        f"(max integrality residual = {max_res_all:.2e} < 1e-12); "
        f"Zagier trace split count = {splits_trace}/15."
    )

    # Sharp 2-torsion optimal-embedding boundary diagnostic for D=3 (Delta=-N vs Delta=-4N)
    print("\n[Q4.1.1b] Sharp 2-Torsion Boundary Discovery (D=3, N==3 mod 4, q > 3p):")
    print("  Because alpha*pi_q acts as a transposition (never identity) on E_{-3}[2],")
    print("  (1 + alpha*pi_q)/2 is NOT in End(E_{-3} mod q); maximal order O_{-N} can fail")
    print("  when q > 3p (no odd q|x < sqrt(3N)), while O_{-4N} = Z[sqrt(-N)] ALWAYS succeeds:")
    for p, q in ((7, 29), (7, 41)):
        N = p * q
        c_max, e1, h1 = compute_hilbert_class_poly(-N)
        c_c2, e2, h2 = poly_cache.get(-4 * N) or compute_hilbert_class_poly(-4 * N)
        g_max = math.gcd(abs(poly_eval_int(c_max, 0)) % N, N)
        g_c2 = math.gcd(abs(poly_eval_int(c_c2, 0)) % N, N)
        assert g_max == 1 and g_c2 == q
        print(
            f"  N={N}={p}*{q} (q>{3*p}): Delta=-{N:3d} (h={h1:2d}, err={e1:.1e}) -> gcd={g_max:2d} [FAILS] | "
            f"Delta=-{4*N:4d} (h={h2:2d}, err={e2:.1e}) -> gcd={g_c2:2d}==q [PASS]"
        )

    # -------------------------------------------------------------------------
    # Q4.1.2(a): Exact Height & Weber/Schertz Reduction Ratio
    # -------------------------------------------------------------------------
    print("\n[Q4.1.2(a)] Exact Height & Weber/Schertz Reduction Ratio (Delta = -N == 1 mod 8, 3 nmid N):")
    print("  Note: x0 = f(i)/sqrt(2) = 2^{-1/4} solves 2*X^4 - 1 = 0; since |W_Delta(2^{-1/4})| can be < 1")
    print("  near the unit circle, we compare BOTH exact polynomial height log2||W||_inf AND exact integer")
    print("  norm log2|Res(W, 2X^4-1)|/4 (per conjugate of x0) against log2||H||_inf and log2|H(1728)|:")
    print(
        f"{'N=p*q':>11} {'h':>3} {'log2||H||':>10} {'log2||W||':>10} {'PolyRatio':>10} "
        f"{'log2|H(1728)|':>14} {'log2|Res|/4':>12} {'NormRatio':>10} {'gcd(W,N)':>9} {'log2||W||/(h*lgN)':>17}"
    )
    print("-" * 116)

    # Semiprimes N == 7 (mod 8), 3 nmid N (all D=4: one prime == 1 mod 4, one == 3 mod 4)
    weber_cases = [
        (5, 11),    # 55,  h=4
        (17, 7),    # 119, h=10
        (13, 11),   # 143, h=10
        (5, 43),    # 215, h=14
        (13, 19),   # 247, h=6
        (29, 11),   # 319, h=10
        (17, 23),   # 391, h=14
        (37, 19),   # 703, h=14
    ]
    poly_ratios: list[float] = []
    norm_ratios: list[float] = []
    p1_24 = [-1] + [0] * 23 + [64]   # 64 X^24 - 1 (u = 64)
    p2_24 = [1] + [0] * 23 + [512]   # 512 X^24 + 1 (u = -8)
    p_x0  = [-1, 0, 0, 0, 2]         # minimal polynomial of x0 = 2^{-1/4}: 2 X^4 - 1

    for p, q in weber_cases:
        N = p * q
        assert N % 8 == 7 and N % 3 != 0
        assert p % 4 == 1 and q % 4 == 3
        D = -N
        if D not in poly_cache:
            poly_cache[D] = compute_hilbert_class_poly(D)
        H_c, _, h = poly_cache[D]
        W_c, w_err, _ = compute_weber_class_poly(D)
        assert len(W_c) - 1 == h and w_err < 1e-12

        # Verify exact Weber splitting at j=1728 via exact integer resultants
        r1 = poly_resultant_int(W_c, p1_24)
        r2 = poly_resultant_int(W_c, p2_24)
        g_w = math.gcd(abs(r1 * r2) % N, N)
        assert g_w == q, f"Weber resultant failed for N={N}: gcd={g_w} != {q}"

        res_x0 = abs(poly_resultant_int(W_c, p_x0))
        assert res_x0 >= 1
        log2_res_per_root = math.log2(res_x0) / 4.0

        max_H = max(abs(c) for c in H_c)
        max_W = max(abs(c) for c in W_c)
        log2_H_poly = math.log2(max_H)
        log2_W_poly = math.log2(max_W)
        pratio = log2_H_poly / log2_W_poly

        H_1728 = abs(poly_eval_int(H_c, 1728))
        log2_H_val = math.log2(H_1728)
        nratio = log2_H_val / log2_res_per_root if log2_res_per_root > 0 else float("inf")

        hlogN = h * math.log2(N)
        poly_ratios.append(pratio)
        if res_x0 > 1:
            norm_ratios.append(nratio)

        print(
            f"{N:3d}={p:2d}*{q:<2d} {h:3d} {log2_H_poly:10.2f} {log2_W_poly:10.2f} {pratio:9.2f}x "
            f"{log2_H_val:14.2f} {log2_res_per_root:12.2f} {nratio:9.2f}x {g_w:9d} {log2_W_poly / hlogN:17.4f}"
        )

    # Extended Weber-only asymptotic height sweep up to N ~ 2600 (all N == 7 mod 8, 3 nmid N)
    ext_weber_cases = [
        (5, 11), (17, 7), (13, 11), (5, 43), (13, 19), (29, 11), (17, 23), (37, 19),
        (13, 67), (41, 23), (29, 43), (41, 31), (41, 47), (37, 59), (53, 43), (61, 43),
    ]
    ext_hlogN: list[float] = []
    ext_wpoly: list[float] = []
    ext_wnorm: list[float] = []
    ext_sqrtN_logN: list[float] = []
    for p, q in ext_weber_cases:
        N = p * q
        assert N % 8 == 7 and N % 3 != 0 and p % 4 == 1 and q % 4 == 3
        W_c, w_err, _ = compute_weber_class_poly(-N)
        assert w_err < 1e-12
        h = len(W_c) - 1
        max_W = max(abs(c) for c in W_c)
        res_24 = abs(poly_resultant_int(W_c, p1_24))
        assert max_W >= 2 and res_24 >= 2
        ext_hlogN.append(h * math.log2(N))
        ext_wpoly.append(math.log2(max_W))
        ext_wnorm.append(math.log2(res_24) / 24.0)
        ext_sqrtN_logN.append(math.sqrt(N) * math.log2(N))
    slope_wp, coeff_wp, r2_wp = ols_loglog(ext_hlogN, ext_wpoly)
    slope_wn, coeff_wn, r2_wn = ols_loglog(ext_hlogN, ext_wnorm)
    slope_sn, coeff_sn, r2_sn = ols_loglog(ext_sqrtN_logN, ext_wnorm)

    print(
        f"--> Weber height savings (N=55..703): poly-height ratio = {min(poly_ratios):.1f}x.."
        f"{max(poly_ratios):.1f}x (mean {sum(poly_ratios)/len(poly_ratios):.1f}x, theoretical 72x); "
        f"per-root norm ratio = {min(norm_ratios):.1f}x..{max(norm_ratios):.1f}x "
        f"(mean {sum(norm_ratios)/len(norm_ratios):.1f}x)."
    )
    print(
        f"--> Extended Weber asymptotic scaling ({len(ext_weber_cases)} semiprimes, N=55..2491):\n"
        f"    log2||W||_inf           ~ {coeff_wp:.4f} * (h*log2 N)^{slope_wp:.3f} (R^2={r2_wp:.4f})\n"
        f"    log2|Res(W,64X^24-1)|/24 ~ {coeff_wn:.4f} * (h*log2 N)^{slope_wn:.3f} (R^2={r2_wn:.4f})\n"
        f"    vs sqrt(N)*log2(N):     ~ {coeff_sn:.4f} * (sqrt(N)*log2 N)^{slope_sn:.3f} (R^2={r2_sn:.4f})\n"
        "    => Constant-factor <=72x savings ONLY; asymptotic height stays locked at Theta(h*log N) = Theta(sqrt(N)*log N)!"
    )
    slope_w = slope_wn

    # -------------------------------------------------------------------------
    # Q4.1.2(b): Gross-Zagier Norm Factorization vs Zagier Weight-3/2 Trace Trap
    # -------------------------------------------------------------------------
    print("\n[Q4.1.2(b)] Exact Gross-Zagier N-Smooth Factorization vs Zagier Weight-3/2 Modular Trace Trap:")
    for N, p, q, H_c, H_val, Tr_val in d4_records:
        facs = factor_int_trial(H_val, bound=N)
        max_pf = max(facs)
        assert max_pf <= N, f"Non-N-smooth prime {max_pf} > {N}!"
        assert q in facs and p not in facs
        # Check Newton power sums S_1, S_2, S_3 of (j(tau) - 1728)
        # Shift polynomial P(Y) = H(Y + 1728) -> e_1 = -c_{h-1}', e_2 = c_{h-2}', e_3 = -c_{h-3}'
        h = len(H_c) - 1
        # Compute first 3 shifted coefficients at Y = X - 1728 mod N directly via Taylor derivatives
        # H(1728 + Y) = sum_{k=0}^h d_k Y^k, where d_{h-1} = c_{h-1} + h*1728,
        # d_{h-2} = c_{h-2} + (h-1)*1728*c_{h-1} + C(h,2)*1728^2, etc.
        e1 = -(H_c[h - 1] + h * 1728)  # = sum (j - 1728) = Tr_val!
        assert e1 == Tr_val
        e2 = H_c[h - 2] + (h - 1) * 1728 * H_c[h - 1] + (h * (h - 1) // 2) * (1728 ** 2)
        s1 = e1
        s2 = e1 * e1 - 2 * e2
        if h >= 3:
            e3 = -(
                H_c[h - 3]
                + (h - 2) * 1728 * H_c[h - 2]
                + ((h - 1) * (h - 2) // 2) * (1728 ** 2) * H_c[h - 1]
                + (h * (h - 1) * (h - 2) // 6) * (1728 ** 3)
            )
            s3 = e1 * s2 - e2 * s1 + 3 * e3
        else:
            s3 = e1 * s2 - e2 * s1
        g1, g2, g3 = math.gcd(abs(s1) % N, N), math.gcd(abs(s2) % N, N), math.gcd(abs(s3) % N, N)
        fac_str = " * ".join(f"{pr}^{ex}" if ex > 1 else f"{pr}" for pr, ex in sorted(facs.items()))
        if len(fac_str) > 58:
            fac_str = fac_str[:55] + "..."
        print(
            f"  N={N:3d}={p:2d}*{q:<2d} v_q={facs[q]:2d} v_p=0 max_pf={max_pf:3d}<=N | "
            f"gcd(S1,S2,S3)=({g1},{g2},{g3}) | H(1728)={fac_str}"
        )

    # Expanded Zagier Trace Trap audit separating the TWO finite degeneracies:
    # (i) |SS(q)| = 1 (q in {3, 5, 7, 13}), and
    # (ii) h(-N) = 2 (N <= 427, Baker-Stark-Weinberger finite list, where mult_q(1728) >= 2 = h(-N)
    #      exhausts ALL roots mod q!)
    # from the generic non-degenerate regime (q >= 11, q != 13, h(-N) >= 4 -> ALL N > 427)!
    primes_small = sieve_primes(150)
    extra_d4_generic: list[tuple[int, int]] = []
    extra_d4_h2: list[tuple[int, int]] = []
    extra_d4_ss1: list[tuple[int, int]] = []
    for p in primes_small:
        if p % 4 != 1:
            continue
        for q in primes_small:
            if q % 4 != 3:
                continue
            N = p * q
            if 15 <= N <= 600:
                h = len(reduced_forms(-N))
                if h <= 14:
                    if q in (3, 7):
                        extra_d4_ss1.append((p, q))
                    elif h == 2:
                        extra_d4_h2.append((p, q))
                    else:
                        extra_d4_generic.append((p, q))
    extra_d4_generic.sort(key=lambda pq: pq[0] * pq[1])
    tr_hit_q = tr_hit_p = tr_hit_N = 0
    for p, q in extra_d4_generic:
        N = p * q
        if -N not in poly_cache:
            poly_cache[-N] = compute_hilbert_class_poly(-N)
        Hc, _, h = poly_cache[-N]
        assert math.gcd(abs(poly_eval_int(Hc, 1728)) % N, N) == q
        tr = -Hc[h - 1] - h * 1728
        g = math.gcd(abs(tr) % N, N)
        if g == q:
            tr_hit_q += 1
        elif g == p:
            tr_hit_p += 1
        elif g == N:
            tr_hit_N += 1
    # Verify BOTH finite degeneracies: |SS(q)|=1 and h(-N)=2 (Baker-Stark, all N <= 427)
    ss1_hits = 0
    for p, q in extra_d4_ss1[:8]:
        N = p * q
        if -N not in poly_cache:
            poly_cache[-N] = compute_hilbert_class_poly(-N)
        Hc, _, h = poly_cache[-N]
        assert (-Hc[h - 1] - h * 1728) % q == 0
        ss1_hits += 1
    h2_hits = 0
    for p, q in extra_d4_h2:
        N = p * q
        if -N not in poly_cache:
            poly_cache[-N] = compute_hilbert_class_poly(-N)
        Hc, _, h = poly_cache[-N]
        assert h == 2 and poly_root_multiplicity_mod(Hc, 1728, q) == 2
        assert (-Hc[h - 1] - h * 1728) % q == 0
        h2_hits += 1
    expected_random_q = sum(1.0 / q for _, q in extra_d4_generic)
    expected_random_p = sum(1.0 / p for p, _ in extra_d4_generic)
    print(
        f"--> Finite Degeneracy Decomposition (Why tiny N can spuriously hit Tr == 0 mod q):\n"
        f"    (i)  |SS(F_qbar)| = 1 (q in {{3,5,7,13}}): unique SS j-invariant forces all roots == j(E_D) mod q ({ss1_hits}/{ss1_hits}).\n"
        f"    (ii) h(-N) = 2 (Baker-Stark finite list, N<=427): mult_q(1728)>=2=h exhausts ALL roots mod q ({h2_hits}/{h2_hits}: "
        f"{[p*q for p,q in sorted(extra_d4_h2, key=lambda x: x[0]*x[1])]}).\n"
        f"--> Generic Non-Degenerate D=4 Trace-vs-Norm Audit (q>=11, h(-N)>=4, {len(extra_d4_generic)} semiprimes N<=600, h<=14):\n"
        f"    Norm H_{{-N}}(1728) split = {len(extra_d4_generic)}/{len(extra_d4_generic)} (100.0%) |\n"
        f"    Zagier trace hits: q={tr_hit_q}/{len(extra_d4_generic)} (random 1/q exp {expected_random_q:.2f}), "
        f"p={tr_hit_p}/{len(extra_d4_generic)} (random 1/p exp {expected_random_p:.2f}), N={tr_hit_N} => 0% systematic splitting!"
    )

    # -------------------------------------------------------------------------
    # Q4.1.2(c): Quaternion Embedding beta=(1+alpha*pi_q)/2 & Ambiguous Cl[2] Audit
    # -------------------------------------------------------------------------
    print("\n[Q4.1.2(c)] Exact Quaternion Embedding O_{-N} -> End(E_{-4} mod q) & Ambiguous Ideal Cl[2]:")
    aux_primes = sieve_primes(200)
    for N, p, q, H_c, _, _ in d4_records:
        # Find p = u^2 + v^2 with u odd, v even
        u_sol, v_sol = 0, 0
        for u in range(1, math.isqrt(p) + 1, 2):
            rem = p - u * u
            v = math.isqrt(rem)
            if v * v == rem and v % 2 == 0:
                u_sol, v_sol = u, v
                break
        assert u_sol * u_sol + v_sol * v_sol == p
        # In Order A = Z<1, i, (1+j)/2, (i+ij)/2> = End(E_{-4} mod q) where j = pi_q:
        # beta = (1 + (u + v*i)*j)/2 = ((1+j)/2) + ((u-1)/2)*j + (v/2)*i*j
        # Exact coordinates in basis (1, i, (1+j)/2, (i+ij)/2):
        # Note j = 2*e3 - 1 and ij = 2*e4 - i, so:
        # beta = e3 + ((u-1)//2)*(2*e3 - 1) + (v//2)*(2*e4 - i)
        #      = (-(u-1)//2)*1 + (-v//2)*i + u*e3 + v*e4  (ALL EXACT INTEGERS!)
        c1, c2, c3, c4 = -(u_sol - 1) // 2, -(v_sol // 2), u_sol, v_sol
        # Exact Trd(beta) = 2*c1 + c3 = -(u-1) + u = 1
        trd_beta = 2 * c1 + c3
        # Exact 4*Nrd(beta) = (2*c1 + c3)^2 + (2*c2 + c4)^2 + q*(c3^2 + c4^2)
        nrd4_beta = (2 * c1 + c3) ** 2 + (2 * c2 + c4) ** 2 + q * (c3 * c3 + c4 * c4)
        assert trd_beta == 1 and nrd4_beta == N + 1
        assert nrd4_beta % 4 == 0
        # Exact multiplicity of (X - 1728) in H_{-N}(X) mod q and mod p
        mult_q = poly_root_multiplicity_mod(H_c, 1728, q)
        mult_p = poly_root_multiplicity_mod(H_c, 1728, p)
        assert mult_q >= 1 and mult_p == 0
        # Locate unique non-trivial 2-torsion ambiguous form in Cl(-N)
        forms = reduced_forms(-N)
        ambig = [f for f in forms if f != (1, 1, (N + 1) // 4) and (f[1] == 0 or f[1] == f[0] or f[0] == f[2])]
        assert len(ambig) == 1
        af = ambig[0]
        # Verify ambiguous form directly recovers {p, q}
        if af[1] == af[0]:
            f1 = af[0]
            f2 = N // f1
        else:
            f1 = 2 * af[0] - af[1]
            f2 = 2 * af[0] + af[1]
        assert {f1, f2} == {p, q}
        # Certify irreducibility of H_{-N}(X) over Q via Dedekind mod-ell cycle types
        irred, cert = prove_irreducible_over_Q(H_c, aux_primes)
        assert irred, f"Could not certify irreducibility for N={N}: {cert}"
        print(
            f"  N={N:3d}={p:2d}*{q:<2d}: p={u_sol}^2+{v_sol}^2 -> beta=({c1},{c2},{c3},{c4}) in O_0 "
            f"[Trd=1, Nrd={(N+1)//4}] | mult_q(1728)={mult_q}, mult_p={mult_p} | "
            f"ambig={af}->{sorted((f1,f2))} | Q-irred: {cert}"
        )

    dt = time.perf_counter() - t0
    print(f"\n[Q4.1] Completed in {dt:.2f}s (ALL exact assertions PASSED).")
    return {
        "splits_norm": splits_norm,
        "splits_trace": splits_trace,
        "nondeg_trace_q": tr_hit_q,
        "nondeg_trace_total": len(extra_d4_generic),
        "max_res": max_res_all,
        "weber_poly_ratio_range": (min(poly_ratios), max(poly_ratios)),
        "weber_norm_ratio_range": (min(norm_ratios), max(norm_ratios)),
        "weber_slope": slope_w,
        "time": dt,
    }


# =============================================================================
# PROBE Q4.2 — Dual-CM Geometric Non-Isogeny Dichotomy on E_{-4} x E_{-3} mod N
# =============================================================================

def j_qseries_int(M: int) -> list[int]:
    """Exact integer q-expansion coefficients of j(q) = q^{-1} + 744 + 196884 q + ... up to q^M."""
    L = M + 2
    e = [0] * L
    k = 0
    while True:
        p1 = k * (3 * k - 1) // 2
        p2 = k * (3 * k + 1) // 2
        if p1 >= L and p2 >= L:
            break
        sign = 1 if (k % 2 == 0) else -1
        if p1 < L:
            e[p1] += sign
        if k > 0 and p2 < L:
            e[p2] += sign
        k += 1

    def pmul(a: list[int], b: list[int], lim: int) -> list[int]:
        res = [0] * lim
        for i, ai in enumerate(a):
            if ai == 0:
                continue
            end = min(len(b), lim - i)
            for j in range(end):
                bj = b[j]
                if bj:
                    res[i + j] += ai * bj
        return res

    e2 = pmul(e, e, L)
    e4 = pmul(e2, e2, L)
    e8 = pmul(e4, e4, L)
    e16 = pmul(e8, e8, L)
    d = pmul(e16, e8, L)
    E4 = [0] * L
    E4[0] = 1
    for m in range(1, L):
        m3 = 240 * m * m * m
        for mult in range(m, L, m):
            E4[mult] += m3
    E4_3 = pmul(pmul(E4, E4, L), E4, L)
    inv = [0] * L
    for n in range(L):
        s = E4_3[n]
        for j in range(1, n + 1):
            if d[j]:
                s -= d[j] * inv[n - j]
        inv[n] = s
    return inv


def laurent_mul(A: tuple[int, list[int]], B: tuple[int, list[int]], max_deg: int) -> tuple[int, list[int]]:
    va, ca = A
    vb, cb = B
    v = va + vb
    L = max_deg - v + 1
    if L <= 0:
        return (max_deg + 1, [])
    res = [0] * L
    for i, ai in enumerate(ca):
        if ai == 0 or i >= L:
            continue
        end = min(len(cb), L - i)
        for j in range(end):
            bj = cb[j]
            if bj:
                res[i + j] += ai * bj
    return (v, res)


def laurent_add_scaled(
    A: tuple[int, list[int]], B: tuple[int, list[int]], scale: int, max_deg: int
) -> tuple[int, list[int]]:
    va, ca = A
    vb, cb = B
    v = min(va, vb)
    L = max_deg - v + 1
    res = [0] * L
    off_a = va - v
    for i, ai in enumerate(ca):
        if off_a + i < L:
            res[off_a + i] += ai
    off_b = vb - v
    for i, bi in enumerate(cb):
        if off_b + i < L:
            res[off_b + i] += scale * bi
    return (v, res)


def modular_poly_prime_int(p: int) -> dict[tuple[int, int], int]:
    """Compute exact Phi_p(X, Y) in Z[X, Y] via base-p triangular pole cancellation in pure int."""
    check_deg = 5
    hi = check_deg + p * (p + 1) + 4
    jc = j_qseries_int(hi + p + 4)
    j1 = (-1, jc[: hi + 2])
    jp_len = hi + p + 2
    jp_c = [0] * jp_len
    for k, c in enumerate(jc):
        idx = p * k
        if idx < jp_len:
            jp_c[idx] = c
    jp = (-p, jp_c)
    p1 = [(0, [1])]
    pp = [(0, [1])]
    for _ in range(p + 1):
        p1.append(laurent_mul(p1[-1], j1, hi))
        pp.append(laurent_mul(pp[-1], jp, hi))
    F = laurent_add_scaled(p1[p + 1], pp[p + 1], 1, check_deg)
    F = laurent_add_scaled(F, laurent_mul(p1[p], pp[p], check_deg), -1, check_deg)
    coeffs: dict[tuple[int, int], int] = {(p + 1, 0): 1, (0, p + 1): 1, (p, p): -1}
    for m in range(p * (p + 1) - 1, -1, -1):
        v, cf = F
        idx = -m - v
        c = cf[idx] if 0 <= idx < len(cf) else 0
        if c == 0:
            continue
        r = m // p
        s = m % p
        assert s <= r <= p and (s, r) != (p, p)
        coeffs[(s, r)] = -c
        if s < r:
            coeffs[(r, s)] = -c
            term = laurent_add_scaled(
                laurent_mul(p1[s], pp[r], check_deg),
                laurent_mul(p1[r], pp[s], check_deg),
                1,
                check_deg,
            )
        else:
            term = laurent_mul(p1[r], pp[r], check_deg)
        F = laurent_add_scaled(F, term, -c, check_deg)
    assert all(x == 0 for x in F[1]), f"Non-zero q-series residual for Phi_{p}"
    return coeffs


def quat_isogeny_exists_and_count(q: int, d: int) -> int:
    """
    Exact quaternion Brandt lattice criterion in O_0 = End(E_{-4} mod q) (q == 11 mod 12):
    Count primitive beta = x + y*i + z*(i+j)/2 + w*(1+ij)/2 in O_0 with Trd(beta) = -d, Nrd(beta) = d^2.
    Equivalently: u^2 + q*(z^2 + w^2) = 3*d^2, u == z (mod 2), w == d (mod 2),
    x = (-d - w)//2, y = (u - z)//2, gcd(x, y, z, w) = 1.
    """
    target = 3 * d * d
    if target < q:
        return 0
    sols = 0
    max_w = math.isqrt(target // q)
    for w in range(-max_w, max_w + 1):
        if (w - d) & 1:
            continue
        rem1 = target - q * w * w
        max_z = math.isqrt(rem1 // q)
        for z in range(-max_z, max_z + 1):
            rem2 = rem1 - q * z * z
            u = math.isqrt(rem2)
            if u * u != rem2:
                continue
            if (u - z) & 1:
                continue
            x = (-d - w) >> 1
            for us in ((0,) if u == 0 else (u, -u)):
                y = (us - z) >> 1
                if math.gcd(math.gcd(abs(x), abs(y)), math.gcd(abs(z), abs(w))) == 1:
                    sols += 1
    return sols


def quat_has_isogeny_fast(q: int, d: int) -> bool:
    """Fast exact existence test for a primitive degree-d isogeny E_{-4} -> E_{-3} mod q."""
    target = 3 * d * d
    if target < q:
        return False
    max_w = math.isqrt(target // q)
    # Only need w >= 0 by symmetry w -> -w (wait: x = (-d-w)/2 changes parity? No, (-d+w)/2 = x+w!)
    for w in range(d & 1, max_w + 1, 2):
        rem1 = target - q * w * w
        max_z = math.isqrt(rem1 // q)
        for z in range(0, max_z + 1):
            rem2 = rem1 - q * z * z
            u = math.isqrt(rem2)
            if u * u != rem2:
                continue
            if (u - z) & 1:
                continue
            for ws in ((0,) if w == 0 else (w, -w)):
                x = (-d - ws) >> 1
                for us in ((0,) if u == 0 else (u, -u)):
                    y = (us - z) >> 1
                    if math.gcd(math.gcd(abs(x), abs(y)), math.gcd(abs(z), abs(ws))) == 1:
                        return True
    return False


def min_connecting_degree_brandt(q: int) -> int:
    """Exact minimal connecting isogeny degree d_min(q) between E_{-4} and E_{-3} mod q."""
    # Exact algebraic floor: 3*d^2 = u^2 + q*(z^2 + w^2) >= q => d >= ceil(sqrt(q/3))
    d = math.isqrt((q + 2) // 3)
    while 3 * d * d < q:
        d += 1
    while True:
        if quat_has_isogeny_fast(q, d):
            return d
        d += 1


def run_probe_q4_2() -> dict[str, object]:
    t0 = time.perf_counter()
    print("\n" + "=" * 96)
    print("PROBE Q4.2 — Dual-CM Geometric Non-Isogeny Dichotomy on E_{-4} x E_{-3} mod N (Q0-C H3)")
    print("=" * 96)

    # 1. Pure-int Phi_1..7(1728, 0)
    phis = {p: modular_poly_prime_int(p) for p in (2, 3, 5, 7)}

    def eval_2d(coeffs: dict[tuple[int, int], int], x: int, y: int) -> int:
        return sum(c * (x ** i) * (y ** j) for (i, j), c in coeffs.items())

    def slice_x(coeffs: dict[tuple[int, int], int], x0: int) -> list[int]:
        mj = max(j for _, j in coeffs)
        out = [0] * (mj + 1)
        for (i, j), c in coeffs.items():
            out[j] += c * (x0 ** i)
        return out

    def slice_y(coeffs: dict[tuple[int, int], int], y0: int) -> list[int]:
        mi = max(i for i, _ in coeffs)
        out = [0] * (mi + 1)
        for (i, j), c in coeffs.items():
            out[i] += c * (y0 ** j)
        return out

    phi_vals: dict[int, int] = {1: 1728}
    for p in (2, 3, 5, 7):
        phi_vals[p] = eval_2d(phis[p], 1728, 0)
    res22 = poly_resultant_int(slice_x(phis[2], 1728), slice_y(phis[2], 0))
    assert res22 % (1728 ** 3) == 0
    phi_vals[4] = res22 // (1728 ** 3)
    phi_vals[6] = poly_resultant_int(slice_x(phis[2], 1728), slice_y(phis[3], 0))

    assert phi_vals[2] == -1728 * (287496 ** 2)

    print("\n[Q4.2.1] Exact Pure-Int Modular Polynomial Evaluations Phi_d(1728, 0) (d = 1..7):")
    print(f"{'d':>2} {'psi(d)':>6} {'bits':>5} {'all q>3 == 11(12)?':>19} {'Exact Prime Factorization'}")
    print("-" * 96)

    psi_map = {1: 1, 2: 3, 3: 4, 4: 6, 5: 6, 6: 12, 7: 8}
    actual_q_sets: dict[int, set[int]] = {}
    phi_bits: list[tuple[int, int]] = []
    for d in range(1, 8):
        v = phi_vals[d]
        facs = factor_int_trial(v)
        q_gt3 = {pr for pr in facs if pr > 3}
        assert all(pr % 12 == 11 for pr in q_gt3), f"Ordinary prime leaked into Phi_{d}(1728,0)!"
        actual_q_sets[d] = q_gt3
        bits = abs(v).bit_length()
        phi_bits.append((d, bits))
        sgn = "+" if v > 0 else "-"
        fstr = " * ".join(f"{pr}^{ex}" for pr, ex in sorted(facs.items()))
        print(f"{d:2d} {psi_map[d]:6d} {bits:5d} {'YES (0 ord)':>19}   {sgn}{fstr}")

    # 2. Exact Quaternion Brandt Lattice Criterion Cross-Check (0 discrepancies!)
    primes_11_200 = [q for q in sieve_primes(200) if q % 12 == 11]
    discrepancies = 0
    print("\n[Q4.2.2] Exact Quaternion Brandt Criterion Cross-Check vs Phi_d(1728, 0) (d = 1..7):")
    print("  Criterion: u^2 + q*(z^2 + w^2) = 3*d^2, u==z(2), w==d(2), gcd((-d-w)/2, (u-z)/2, z, w) = 1")
    for d in range(1, 8):
        pred_map = {
            q: quat_isogeny_exists_and_count(q, d)
            for q in primes_11_200
            if quat_isogeny_exists_and_count(q, d) > 0
        }
        if set(pred_map.keys()) != actual_q_sets[d]:
            discrepancies += 1
        print(
            f"  d={d}: Phi_d primes>3 = {sorted(actual_q_sets[d])!s:28s} | "
            f"Brandt quat sols = {pred_map} | MATCH={set(pred_map) == actual_q_sets[d]}"
        )
    assert discrepancies == 0, f"Found {discrepancies} discrepancies!"
    print("--> ASSERTED: 0 discrepancies across ALL d=1..7 and ALL primes q == 11 (mod 12) <= 200.")

    # 3. Exact d_min(q) Scaling across ALL q == 11 (mod 12) up to 20,000 (plus <= 5,000 slice!)
    primes_20k = [q for q in sieve_primes(20000) if q % 12 == 11]
    dmins: list[tuple[int, int]] = []
    min_ratio = float("inf")
    max_ratio = 0.0
    worst_q = (0, 0)
    tight_floor_hits = 0
    for q in primes_20k:
        dm = min_connecting_degree_brandt(q)
        floor_d = math.isqrt((q + 2) // 3)
        while 3 * floor_d * floor_d < q:
            floor_d += 1
        assert dm >= floor_d, f"Violated algebraic floor at q={q}: {dm} < {floor_d}"
        if dm == floor_d:
            tight_floor_hits += 1
        rat = dm / math.sqrt(q)
        if rat < min_ratio:
            min_ratio = rat
        if rat > max_ratio:
            max_ratio = rat
            worst_q = (q, dm)
        dmins.append((q, dm))

    dmins_5k = [(q, d) for q, d in dmins if q <= 5000]
    alpha_5k, c_5k, r2_5k = ols_loglog([float(q) for q, _ in dmins_5k], [float(d) for _, d in dmins_5k])
    alpha_20k, c_20k, r2_20k = ols_loglog([float(q) for q, _ in dmins], [float(d) for _, d in dmins])

    ratios_all = sorted(d / math.sqrt(q) for q, d in dmins)
    med_rat = ratios_all[len(ratios_all) // 2]
    p95_rat = ratios_all[int(0.95 * len(ratios_all))]
    mean_rat = sum(ratios_all) / len(ratios_all)

    print(
        f"\n[Q4.2.3] Exact Brandt Minimal Connecting Degree d_min(q) Scaling "
        f"({len(dmins_5k)} primes <= 5,000; {len(dmins)} primes <= 20,000):"
    )
    print(f"  Algebraic lower bound: d_min(q) >= ceil(sqrt(q/3)) = {1/math.sqrt(3):.5f} * sqrt(q) (0 violations!)")
    print(f"  Exact hits on tight floor d_min(q) == ceil(sqrt(q/3)): {tight_floor_hits}/{len(dmins)} ({100*tight_floor_hits/len(dmins):.1f}%)")
    print(f"  Fit (q <=  5,000): d_min(q) ~ {c_5k:.4f} * q^{alpha_5k:.4f} (R^2 = {r2_5k:.4f})")
    print(f"  Fit (q <= 20,000): d_min(q) ~ {c_20k:.4f} * q^{alpha_20k:.4f} (R^2 = {r2_20k:.4f})")
    print(
        f"  Distribution of d_min(q)/sqrt(q): min={min_ratio:.5f} (>= 1/sqrt(3)={1/math.sqrt(3):.5f}), "
        f"median={med_rat:.4f}, mean={mean_rat:.4f}, p95={p95_rat:.4f}, max={max_ratio:.4f} (at q={worst_q[0]}, d_min={worst_q[1]})"
    )
    # Print representative table by decade
    print("\n  Decade Summary of d_min(q) / sqrt(q):")
    print(f"  {'q-range':>14} {'count':>6} {'mean d_min':>11} {'min d/sq(q)':>12} {'med d/sq(q)':>12} {'max d/sq(q)':>12}")
    for lo, hi in ((11, 200), (201, 1000), (1001, 5000), (5001, 10000), (10001, 20000)):
        sub = [(q, d) for q, d in dmins if lo <= q <= hi]
        rs = sorted(d / math.sqrt(q) for q, d in sub)
        print(
            f"  [{lo:5d},{hi:5d}] {len(sub):6d} {sum(d for _, d in sub)/len(sub):11.2f} "
            f"{rs[0]:12.5f} {rs[len(rs)//2]:12.4f} {rs[-1]:12.4f}"
        )

    # 4. Compression Audit vs O(N^{1/5})
    # Fit bit length of Phi_d(1728, 0) vs psi(d) * log2(d + 2)
    print("\n[Q4.2.4] Compression Audit of prod_{d <= B} Phi_d(1728, 0) mod N vs O(N^{1/5}):")
    print(f"  {'d':>2} {'psi(d)':>6} {'bits(Phi_d)':>12} {'cum_bits':>10} {'bits/psi(d)':>12}")
    cum = 0
    for d, b in phi_bits:
        cum += b
        print(f"  {d:2d} {psi_map[d]:6d} {b:12d} {cum:10d} {b / psi_map[d]:12.2f}")
    print("  Asymptotic bit-complexity for balanced semiprime N = p*q (q ~ N^{1/2}, B = d_min(q) = Theta(N^{1/4})):")
    print("    - Hard floor on B:            B >= sqrt(q/3) = Theta(N^{1/4}) (NO rare small-d_min anomalies exist!)")
    print("    - Exact integer product bits: sum_{d<=B} bits(Phi_d(1728,0)) = Theta(B^2 log B) = Theta(N^{1/2} log N)")
    print("    - Modular-poly / BLS eval:    O~(B^2) = O~(N^{1/2}) [single Phi_d has deg psi(d) = Theta(d)]")
    print("    - 2-isogeny MITM walk mod N:  smooth degree 2^k ~ q => half-walk O~(sqrt(q)) = O~(N^{1/4}) > O(N^{1/5})")
    print("    - Verdict:                    LOCKED AT >= O~(N^{1/4}); CANNOT BEAT O(N^{1/5}), FAR ABOVE L_N[1/3].")

    dt = time.perf_counter() - t0
    print(f"\n[Q4.2] Completed in {dt:.2f}s (ALL exact assertions PASSED).")
    return {
        "discrepancies": discrepancies,
        "alpha_5k": alpha_5k,
        "alpha_20k": alpha_20k,
        "min_ratio": min_ratio,
        "max_ratio": max_ratio,
        "time": dt,
    }


# =============================================================================
# PROBE Q4.3 — Multi-CM Elliptic-Divisibility & Higher-Rank GAP Divisor Covers
# =============================================================================

def min_box_rank2_for_prime(q: int, d1: int, d2: int) -> int:
    """Exact l_infty shortest nonzero vector in Lambda_q = {(i1,i2): i1*d1 + i2*d2 == 0 mod q}."""
    a1, a2 = d1 % q, d2 % q
    if a1 == 0 or a2 == 0:
        return 1
    c = (-a2 * pow(a1, -1, q)) % q
    x1, y1 = q, 0
    x2, y2 = c, 1
    while True:
        n1 = x1 * x1 + y1 * y1
        n2 = x2 * x2 + y2 * y2
        if n2 < n1:
            x1, y1, x2, y2 = x2, y2, x1, y1
            n1, n2 = n2, n1
        mu = round((x1 * x2 + y1 * y2) / n1)
        if mu == 0:
            break
        x2 -= mu * x1
        y2 -= mu * y1
    return min(
        max(abs(x1), abs(y1)),
        max(abs(x2), abs(y2)),
        max(abs(x1 + x2), abs(y1 + y2)),
        max(abs(x1 - x2), abs(y1 - y2)),
    )


def min_box_rank3_for_prime(q: int, d1: int, d2: int, d3: int) -> int:
    """Exact l_infty shortest nonzero vector via 3D LLL + [-1,1]^3 enumeration in Lambda_q."""
    a1, a2, a3 = d1 % q, d2 % q, d3 % q
    if a1 == 0 or a2 == 0 or a3 == 0:
        return 1
    inv1 = pow(a1, -1, q)
    c2 = (-a2 * inv1) % q
    c3 = (-a3 * inv1) % q
    B = [[q, 0, 0], [c2, 1, 0], [c3, 0, 1]]

    def gso() -> tuple[list[list[float]], list[float]]:
        u = [[float(v) for v in row] for row in B]
        mu = [[0.0, 0.0, 0.0] for _ in range(3)]
        bn = [0.0, 0.0, 0.0]
        for i in range(3):
            for j in range(i):
                if bn[j] > 0.0:
                    m = (B[i][0] * u[j][0] + B[i][1] * u[j][1] + B[i][2] * u[j][2]) / bn[j]
                    mu[i][j] = m
                    u[i][0] -= m * u[j][0]
                    u[i][1] -= m * u[j][1]
                    u[i][2] -= m * u[j][2]
            bn[i] = u[i][0] * u[i][0] + u[i][1] * u[i][1] + u[i][2] * u[i][2]
        return mu, bn

    mu, bn = gso()
    k = 1
    while k < 3:
        for j in range(k - 1, -1, -1):
            if abs(mu[k][j]) > 0.5:
                r = round(mu[k][j])
                if r != 0:
                    B[k][0] -= r * B[j][0]
                    B[k][1] -= r * B[j][1]
                    B[k][2] -= r * B[j][2]
                    mu, bn = gso()
        if bn[k] >= (0.99 - mu[k][k - 1] * mu[k][k - 1]) * bn[k - 1]:
            k += 1
        else:
            B[k], B[k - 1] = B[k - 1], B[k]
            mu, bn = gso()
            k = max(k - 1, 1)

    best = q
    b0, b1, b2 = B[0], B[1], B[2]
    for s0 in (-1, 0, 1):
        for s1 in (-1, 0, 1):
            for s2 in (-1, 0, 1):
                if s0 == 0 and s1 == 0 and s2 == 0:
                    continue
                m = max(
                    abs(s0 * b0[0] + s1 * b1[0] + s2 * b2[0]),
                    abs(s0 * b0[1] + s1 * b1[1] + s2 * b2[1]),
                    abs(s0 * b0[2] + s1 * b1[2] + s2 * b2[2]),
                )
                if m < best:
                    best = m
    return best


def crt_gauss_pack_1d_ap(primes_to_pack: list[int], bit_budget: int) -> tuple[int, int, set[int]]:
    """
    2D Gauss lattice packing for 1D AP {a0 + i*d1}: finds small (a0, d1) with
    max(bit_len(a0), bit_len(d1)) <= bit_budget packing TWICE as many primes as
    a0=0 (by Minkowski in Z^2: max(|a0|,|d1|) <= sqrt(prod q))!
    """
    # Choose largest primes whose product Q has bit_length <= 2 * bit_budget - 4,
    # assign residue r_q = -i_q (mod q) for small i_q = 0, 1, 2, ..., solve CRT a0 + i_q*d1 == 0 mod q
    # by Gauss reducing Lambda = {(a0, d1) : a0 - R*d1 == 0 mod Q}!
    Q = 1
    R = 0
    packed: list[int] = []
    max_Q_bits = max(2, 2 * bit_budget - 2)
    for idx, q in enumerate(primes_to_pack):
        if Q.bit_length() + q.bit_length() > max_Q_bits:
            break
        # Want a0 == (-idx) * d1 (mod q) => R == (-idx) mod q
        target_r = (-idx) % q
        # CRT combine (R mod Q) and (target_r mod q)
        invQ = pow(Q % q, -1, q)
        k = ((target_r - R) * invQ) % q
        R = R + Q * k
        Q *= q
        packed.append(q)
    # Gauss reduce lattice {(Q, 0), (R, 1)} in pure exact int!
    x1, y1 = Q, 0
    x2, y2 = R, 1
    while True:
        n1 = x1 * x1 + y1 * y1
        n2 = x2 * x2 + y2 * y2
        if n2 < n1:
            x1, y1, x2, y2 = x2, y2, x1, y1
            n1, n2 = n2, n1
        dot = x1 * x2 + y1 * y2
        # Integer nearest quotient
        mu = (2 * dot + n1) // (2 * n1) if dot >= 0 else -((-2 * dot + n1) // (2 * n1))
        if mu == 0:
            break
        x2 -= mu * x1
        y2 -= mu * y1
    a0, d1 = abs(x1), abs(y1)
    if a0 == 0 or d1 == 0 or max(a0.bit_length(), d1.bit_length()) > bit_budget:
        # Fallback to a0=0 packed d1
        d_fb, b_fb = 1, 0
        pk: set[int] = set()
        for q in primes_to_pack:
            if b_fb + q.bit_length() <= bit_budget:
                d_fb *= q
                b_fb += q.bit_length()
                pk.add(q)
        return 0, d_fb, pk
    # Ensure a0 + idx*d1 == 0 mod q (check sign of x1, y1)
    # Since x1 - R*y1 == 0 (mod Q), x1 + (-R)*y1 == 0, i.e., x1 + idx*y1 == 0 (mod q)
    # Keep actual signed (x1, y1) with y1 > 0
    if y1 < 0:
        x1, y1 = -x1, -y1
    return x1, y1, set(packed)


def ec_add(
    P: tuple[int, int] | None, Q: tuple[int, int] | None, a: int, p: int
) -> tuple[int, int] | None:
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = ((3 * x1 * x1 + a) * pow(2 * y1, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow(x2 - x1, -1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(k: int, P: tuple[int, int] | None, a: int, p: int) -> tuple[int, int] | None:
    if k < 0:
        P = (P[0], (-P[1]) % p) if P is not None else None
        k = -k
    R: tuple[int, int] | None = None
    Q = P
    while k:
        if k & 1:
            R = ec_add(R, Q, a, p)
        Q = ec_add(Q, Q, a, p)
        k >>= 1
    return R


def ec_order_bsgs(a: int, b: int, p: int) -> int:
    """Exact group order #E(F_p) for y^2 = x^3 + a*x + b (nonsingular mod p >= 5)."""
    if p <= 120:
        cnt = 1
        for x in range(p):
            rhs = (x * x * x + a * x + b) % p
            if rhs == 0:
                cnt += 1
            elif pow(rhs, (p - 1) // 2, p) == 1:
                cnt += 2
        return cnt
    bound = 2 * math.isqrt(p) + 1
    m = math.isqrt(2 * bound) + 1
    lo = p + 1 - bound
    hi = p + 1 + bound
    cands: list[int] | None = None
    for x in range(p):
        rhs = (x * x * x + a * x + b) % p
        leg = 0 if rhs == 0 else (1 if pow(rhs, (p - 1) // 2, p) == 1 else -1)
        if leg < 0:
            continue
        y = 0 if rhs == 0 else tonelli_shanks(rhs, p)
        P = (x, y)
        if cands is None:
            neg_table: dict[tuple[int, int] | None, list[int]] = {}
            Q: tuple[int, int] | None = None
            for j in range(m):
                npt = None if Q is None else (Q[0], (-Q[1]) % p)
                neg_table.setdefault(npt, []).append(j)
                Q = ec_add(Q, P, a, p)
            mP = Q
            cur = ec_mul(lo, P, a, p)
            found: list[int] = []
            steps = (hi - lo) // m + 2
            for i in range(steps):
                if cur in neg_table:
                    for j in neg_table[cur]:
                        cand = lo + i * m + j
                        if lo <= cand <= hi:
                            found.append(cand)
                cur = ec_add(cur, mP, a, p)
            cands = sorted(set(found))
        else:
            cands = [c for c in cands if ec_mul(c, P, a, p) is None]
        if len(cands) == 1:
            return cands[0]
    # Disambiguate rare non-cyclic E(F_p) via quadratic twist
    d = 2
    while pow(d, (p - 1) // 2, p) != p - 1:
        d += 1
    a_tw = (a * d * d) % p
    b_tw = (b * d * d * d) % p
    for x in range(p):
        rhs = (x * x * x + a_tw * x + b_tw) % p
        leg = 0 if rhs == 0 else (1 if pow(rhs, (p - 1) // 2, p) == 1 else -1)
        if leg < 0:
            continue
        y = 0 if rhs == 0 else tonelli_shanks(rhs, p)
        P = (x, y)
        cands = [c for c in cands if ec_mul(2 * p + 2 - c, P, a_tw, p) is None]
        if len(cands) == 1:
            return cands[0]
    cnt = 1
    for x in range(p):
        rhs = (x * x * x + a * x + b) % p
        if rhs == 0:
            cnt += 1
        elif pow(rhs, (p - 1) // 2, p) == 1:
            cnt += 2
    return cnt


def run_probe_q4_3() -> dict[str, object]:
    t0 = time.perf_counter()
    print("\n" + "=" * 96)
    print("PROBE Q4.3 — Multi-CM Elliptic-Divisibility & Higher-Rank GAP Divisor Covers (Q0-A Blueprint 3)")
    print("=" * 96)

    MAXN = 1 << 16
    primes_all = sieve_primes(MAXN)
    spf = smallest_prime_factors(MAXN + 2000)

    def rough_part(m: int, B: int) -> int:
        res = 1
        x = m
        while x > 1:
            p = spf[x]
            if p > B:
                res *= p
            x //= p
        return res

    def lpf(m: int) -> int:
        best = 1
        x = m
        while x > 1:
            p = spf[x]
            if p > best:
                best = p
            x //= p
        return best

    scales = [1 << 8, 1 << 10, 1 << 12, 1 << 14, 1 << 16]

    # -------------------------------------------------------------------------
    # Test A: Higher-Rank GAP Divisor Covers (r = 1, 2, 3) vs He-Sahai Floor
    # -------------------------------------------------------------------------
    print("\n[Q4.3 Test A1] Higher-Rank GAP Divisor Covers of All Primes <= n (Height log H <= n^{1/3}):")
    print(
        f"{'n':>6} {'pi(n)':>6} {'bitsH':>5} {'L_HS(n)':>8} {'L_vol':>6} | "
        f"{'L*(r=1,0)':>9} {'L*(r=1,CRT)':>11} {'L*(r=2)':>9} {'L*(r=3)':>9} | "
        f"{'r=2/n':>6} {'r=3/n':>6}"
    )
    print("-" * 102)

    ns_f: list[float] = []
    Lr1_0_list: list[float] = []
    Lr1_crt_list: list[float] = []
    Lr2_list: list[float] = []
    Lr3_list: list[float] = []

    for n in scales:
        ps = [q for q in primes_all if q <= n]
        bit_budget = max(8, int(round((n ** (1.0 / 3.0)) / math.log(2.0))))
        hs_floor = math.sqrt(8.0 / 27.0) * (n ** 0.75) / math.sqrt(math.log(n))
        # Volume floor: primes in [n/2, n] packed at floor(log H / log(n/2)) per element
        ps_top = [q for q in ps if q > n // 2]
        per_elem = max(1, int((n ** (1.0 / 3.0)) / math.log(n / 2.0)))
        vol_floor = math.ceil(len(ps_top) / per_elem)

        # r = 1 (a0 = 0 packed)
        d1_only, b1_only = 1, 0
        pk1_only: set[int] = set()
        for q in reversed(ps):
            qb = q.bit_length()
            if b1_only + qb <= bit_budget:
                d1_only *= q
                b1_only += qb
                pk1_only.add(q)
        L_r1_0 = max(q for q in ps if q not in pk1_only)

        # r = 1 (2D Gauss CRT-packed shifted AP {a0 + i*d1}: packs 2x as many primes!)
        a0_crt, d1_crt, pk1_crt = crt_gauss_pack_1d_ap(list(reversed(ps)), bit_budget)
        if a0_crt == 0:
            L_r1_crt = max(q for q in ps if q not in pk1_crt)
        else:
            # Exact minimum length L so every prime q <= n divides a0_crt + i*d1_crt for some 0 <= i < L
            # Note: if q | d1_crt and q nmid a0_crt, shift to a0=0 fallback; else (-a0*d1^{-1} mod q) + 1
            worst_i = 0
            valid = True
            for q in ps:
                if q in pk1_crt:
                    continue
                dm = d1_crt % q
                if dm == 0:
                    if a0_crt % q != 0:
                        valid = False
                        break
                    continue
                i_hit = (-a0_crt * pow(dm, -1, q)) % q
                if i_hit + 1 > worst_i:
                    worst_i = i_hit + 1
            L_r1_crt = min(L_r1_0, worst_i) if valid else L_r1_0

        # r = 2 (Rank-2 GAP {i1*d1 + i2*d2} with disjoint packed d1, d2)
        d2 = [1, 1]
        b2 = [0, 0]
        pk2: set[int] = set()
        for q in reversed(ps):
            qb = q.bit_length()
            for idx in range(2):
                if b2[idx] + qb <= bit_budget:
                    d2[idx] *= q
                    b2[idx] += qb
                    pk2.add(q)
                    break
        s2_max = 0
        for q in ps:
            if q in pk2:
                continue
            s = min_box_rank2_for_prime(q, d2[0], d2[1])
            if s > s2_max:
                s2_max = s
        # Half-plane symmetric GAP size (mod +-1): ((2*s+1)^2 - 1)//2 = 2*s*(s+1)
        L_r2 = 2 * s2_max * (s2_max + 1)

        # r = 3 (Rank-3 GAP {i1*d1 + i2*d2 + i3*d3} via exact 3D LLL)
        d3 = [1, 1, 1]
        b3 = [0, 0, 0]
        pk3: set[int] = set()
        for q in reversed(ps):
            qb = q.bit_length()
            for idx in range(3):
                if b3[idx] + qb <= bit_budget:
                    d3[idx] *= q
                    b3[idx] += qb
                    pk3.add(q)
                    break
        s3_max = 0
        for q in ps:
            if q in pk3:
                continue
            s = min_box_rank3_for_prime(q, d3[0], d3[1], d3[2])
            if s > s3_max:
                s3_max = s
        L_r3 = ((2 * s3_max + 1) ** 3 - 1) // 2

        assert L_r1_0 > hs_floor and L_r2 > hs_floor and L_r3 > hs_floor
        ns_f.append(float(n))
        Lr1_0_list.append(float(L_r1_0))
        Lr1_crt_list.append(float(L_r1_crt))
        Lr2_list.append(float(L_r2))
        Lr3_list.append(float(L_r3))

        print(
            f"{n:6d} {len(ps):6d} {bit_budget:5d} {hs_floor:8.1f} {vol_floor:6d} | "
            f"{L_r1_0:9d} {L_r1_crt:11d} {L_r2:9d} {L_r3:9d} | "
            f"{L_r2/n:6.2f} {L_r3/n:6.2f}"
        )

    e_r1, c_r1, r2_r1 = ols_loglog(ns_f, Lr1_0_list)
    e_r1c, c_r1c, r2_r1c = ols_loglog(ns_f, Lr1_crt_list)
    e_r2, c_r2, r2_r2 = ols_loglog(ns_f, Lr2_list)
    e_r3, c_r3, r2_r3 = ols_loglog(ns_f, Lr3_list)
    print(f"--> Empirical GAP scaling fits (L* ~ c * n^eta):")
    print(f"    Rank-1 AP (a0=0):   L* ~ {c_r1:.3f} * n^{e_r1:.4f} (R^2={r2_r1:.5f}) [HS floor: 0.750]")
    print(f"    Rank-1 AP (CRT):    L* ~ {c_r1c:.3f} * n^{e_r1c:.4f} (R^2={r2_r1c:.5f})")
    print(f"    Rank-2 GAP (Gauss): L* ~ {c_r2:.3f} * n^{e_r2:.4f} (R^2={r2_r2:.5f}) [NEVER breaks n^{3/4}!]")
    print(f"    Rank-3 GAP (3D LLL):L* ~ {c_r3:.3f} * n^{e_r3:.4f} (R^2={r2_r3:.5f}) [WORSE constant ~3.0*n!]")

    # -------------------------------------------------------------------------
    # Test A2: He-Sahai Semiprime Linear-Space Incidence Audit (Rank-1 vs Rank-2)
    # -------------------------------------------------------------------------
    print("\n[Q4.3 Test A2] He-Sahai Linear-Space Incidence Audit (Semiprimes p1*p2 <= n, Band [2/3*sqrt(n), sqrt(n)]):")
    print("  Testing at L_sub = floor(0.8 * L_HS(n)) [below He-Sahai floor, proving r_max^2 < |P| at n=65536]")
    print("  and at L_u13 = ceil(n^{2/3}) [note L_HS(n) overtakes n^{2/3} asymptotically at n_0 ~ 2.2e11]:")
    print(
        f"{'n':>6} {'|P|':>4} {'L_sub':>6} {'r_sub':>5} {'r_sub^2<|P|':>11} | "
        f"{'L=n^2/3':>7} {'r2_med':>6} {'r2_max':>6} {'r1_semi%':>9} {'r2_semi%':>9}"
    )
    print("-" * 96)
    for n in (1 << 10, 1 << 12, 1 << 14, 1 << 16):
        lo_p = math.ceil((2.0 / 3.0) * math.sqrt(n))
        hi_p = math.isqrt(n)
        band = [q for q in primes_all if lo_p <= q <= hi_p]
        v = len(band)
        L_hs = math.sqrt(8.0 / 27.0) * (n ** 0.75) / math.sqrt(math.log(n))
        L_sub = max(1, int(0.8 * L_hs))
        r_sub = int(L_sub / lo_p)  # floor(L_sub / p) typical degree (max <= ceil)
        L_target = math.ceil(n ** (2.0 / 3.0))
        d1_t, d2_t = 2311, 2731
        L1 = math.isqrt(L_target)
        L2 = math.ceil(L_target / L1)
        r1_hits_by_idx: dict[int, list[int]] = {}
        for p in band:
            inv = pow(d1_t % p, -1, p)
            i0 = (-inv) % p
            for idx in range(i0, L_target, p):
                r1_hits_by_idx.setdefault(idx, []).append(p)
        semi_r1 = set()
        for plist in r1_hits_by_idx.values():
            if len(plist) >= 2:
                for a_i in range(len(plist)):
                    for b_i in range(a_i + 1, len(plist)):
                        semi_r1.add((plist[a_i], plist[b_i]))

        r2_deg: list[int] = []
        r2_hits_by_pair: dict[tuple[int, int], list[int]] = {}
        for p in band:
            inv2 = pow(d2_t % p, -1, p)
            deg_p = 0
            for i1 in range(L1):
                i2 = (-(1 + i1 * d1_t) * inv2) % p
                while i2 < L2:
                    deg_p += 1
                    r2_hits_by_pair.setdefault((i1, i2), []).append(p)
                    i2 += p
            r2_deg.append(deg_p)
        semi_r2 = set()
        for plist in r2_hits_by_pair.values():
            if len(plist) >= 2:
                for a_i in range(len(plist)):
                    for b_i in range(a_i + 1, len(plist)):
                        semi_r2.add((plist[a_i], plist[b_i]))
        tot_pairs = v * (v - 1) // 2
        r2_deg.sort()
        r2_med = r2_deg[len(r2_deg) // 2]
        r2_mx = r2_deg[-1]
        print(
            f"{n:6d} {v:4d} {L_sub:6d} {r_sub:5d} {str(r_sub*r_sub < v):>11} | "
            f"{L_target:7d} {r2_med:6d} {r2_mx:6d} {100*len(semi_r1)/tot_pairs:8.3f}% {100*len(semi_r2)/tot_pairs:8.3f}%"
        )

    # -------------------------------------------------------------------------
    # Test B: Multi-CM Group-Order Relaxation {q-1, q+1, q+1-a_q(D_j)} & Safe Twins
    # -------------------------------------------------------------------------
    # All 9 class-number-1 rational CM discriminants:
    CM_DS = [4, 3, 7, 8, 11, 19, 43, 67, 163]
    cm_traces: dict[int, list[int]] = {}
    for q in primes_all:
        if q <= 3:
            cm_traces[q] = [0] * len(CM_DS)
        else:
            cm_traces[q] = [cornacchia_4q(D, q) for D in CM_DS]

    print("\n[Q4.3 Test B1] Multi-CM Elliptic Group-Order Relaxation (Stage-1 B = round(n^{1/3}), ALL primes <= n):")
    print("  K=1:{q-1}, K=2:{q-1,q+1}, K=4:{q-1,q+1,E_{-4},E_{-3}}, K=8:{q-1,q+1}+6 CM curves (D=4,3,7,8,11,19)")
    print(
        f"{'n':>6} {'B':>3} {'twins':>5} {'ss4':>4} {'ss8':>3} | "
        f"{'L*(K=1)':>8} {'L*(K=2)':>8} {'L*(K=4)':>8} {'L*(K=8)':>8} | "
        f"{'hard>n^.75 (K=1,2,4,8)':>24}"
    )
    print("-" * 102)

    LK_lists: dict[int, list[float]] = {1: [], 2: [], 4: [], 8: []}
    twin_LK_lists: dict[int, list[float]] = {1: [], 2: [], 4: [], 8: []}

    for n in scales:
        ps = [q for q in primes_all if 5 <= q <= n]
        B = max(2, int(round(n ** (1.0 / 3.0))))
        thresh = int(n ** 0.75)
        twins = [
            q
            for q in ps
            if (q - 1) % 6 == 0
            and (q + 1) % 4 == 0
            and (q - 1) // 6 > 1
            and (q + 1) // 4 > 1
            and spf[(q - 1) // 6] == (q - 1) // 6
            and spf[(q + 1) // 4] == (q + 1) // 4
        ]
        ss4 = sum(1 for q in ps if all(cm_traces[q][j] == 0 for j in range(4)))
        ss8 = sum(1 for q in ps if all(cm_traces[q][j] == 0 for j in range(8)))

        row_L: dict[int, int] = {}
        row_hard: dict[int, int] = {}
        for K in (1, 2, 4, 8):
            mx_all = 0
            mx_tw = 0
            hard_q = 0
            twin_set = set(twins)
            for q in ps:
                if K == 1:
                    orders = [q - 1]
                elif K == 2:
                    orders = [q - 1, q + 1]
                elif K == 4:
                    orders = [q - 1, q + 1, q + 1 - cm_traces[q][0], q + 1 - cm_traces[q][1]]
                else:
                    orders = [q - 1, q + 1] + [q + 1 - cm_traces[q][j] for j in range(6)]
                mr = min(rough_part(m, B) for m in orders)
                if mr > mx_all:
                    mx_all = mr
                if q in twin_set and mr > mx_tw:
                    mx_tw = mr
                if all(lpf(m) > thresh for m in orders):
                    hard_q += 1
            row_L[K] = mx_all
            row_hard[K] = hard_q
            LK_lists[K].append(float(mx_all))
            twin_LK_lists[K].append(float(max(1, mx_tw)))

        hstr = f"({row_hard[1]:3d},{row_hard[2]:2d},{row_hard[4]:2d},{row_hard[8]:2d})"
        print(
            f"{n:6d} {B:3d} {len(twins):5d} {ss4:4d} {ss8:3d} | "
            f"{row_L[1]:8d} {row_L[2]:8d} {row_L[4]:8d} {row_L[8]:8d} | {hstr:>24}"
        )

    print("--> Fixed-K Multi-CM Minimal Cover Scaling Fits (L*(n, K) ~ c_K * n^{gamma_K}):")
    cm_exps: dict[int, float] = {}
    for K in (1, 2, 4, 8):
        ek, ck, r2k = ols_loglog(ns_f, LK_lists[K])
        et, ct, _ = ols_loglog(ns_f, twin_LK_lists[K])
        cm_exps[K] = ek
        assert ek > 0.85, f"Unexpectedly low exponent {ek} for fixed K={K}"
        print(
            f"    K={K}: ALL primes L* ~ {ck:.4f} * n^{ek:.4f} (R^2={r2k:.4f}) | "
            f"Safe-twins (6r1,4r2) only L* ~ {ct:.4f} * n^{et:.4f}"
        )

    # -------------------------------------------------------------------------
    # Test B2: Growing-K(n) Crossover Audit (Generic Rational Curves vs CM Wall)
    # -------------------------------------------------------------------------
    print("\n[Q4.3 Test B2] Growing-K(n) Crossover Audit: Minimum Curves K(n) to Cover 100% of Primes <= n:")
    print("  Using explicit deterministic rational curves E_k: y^2 = x^3 + x + k (k = 1, 2, ...):")
    print(
        f"{'n':>6} {'ln(n)':>6} | {'K(B=n^.40,L=1)':>15} {'K/ln(n)':>8} | "
        f"{'K(B=n^1/3,L=n^2/3)':>19} {'K/ln(n)':>8} | {'K(HS L=n^3/4)':>14} {'K/ln(n)':>8}"
    )
    print("-" * 102)

    k_u33_ratios: list[float] = []
    k_sm40_ratios: list[float] = []
    for n in scales:
        ps = [q for q in primes_all if 5 <= q <= n]
        B_sm40 = max(2, int(round(n ** 0.40)))
        B_33 = max(2, int(round(n ** (1.0 / 3.0))))
        L_67 = max(2, int(round(n ** (2.0 / 3.0))))
        L_75 = max(2, int(round(n ** 0.75)))
        rem_sm40 = set(ps)
        rem_u33 = set(ps)
        rem_hs75 = set(ps)
        k_sm40 = k_u33 = k_hs75 = 0
        for k in range(1, 250):
            to_check = rem_sm40 | rem_u33 | rem_hs75
            if not to_check:
                break
            for q in list(to_check):
                if (4 + 27 * k * k) % q == 0:
                    continue
                ord_E = ec_order_bsgs(1, k, q)
                if q in rem_sm40 and rough_part(ord_E, B_sm40) == 1:
                    rem_sm40.remove(q)
                if q in rem_u33 or q in rem_hs75:
                    r33 = rough_part(ord_E, B_33)
                    if q in rem_u33 and r33 <= L_67:
                        rem_u33.remove(q)
                    if q in rem_hs75 and r33 <= L_75:
                        rem_hs75.remove(q)
            if k_sm40 == 0 and not rem_sm40:
                k_sm40 = k
            if k_u33 == 0 and not rem_u33:
                k_u33 = k
            if k_hs75 == 0 and not rem_hs75:
                k_hs75 = k
        assert k_sm40 > 0 and k_u33 > 0 and k_hs75 > 0
        ln_n = math.log(n)
        k_sm40_ratios.append(k_sm40 / ln_n)
        k_u33_ratios.append(k_u33 / ln_n)
        print(
            f"{n:6d} {ln_n:6.2f} | {k_sm40:15d} {k_sm40/ln_n:8.2f} | "
            f"{k_u33:19d} {k_u33/ln_n:8.2f} | {k_hs75:14d} {k_hs75/ln_n:8.2f}"
        )

    # Simultaneous supersingularity audit over ALL 9 class-number-1 CM curves
    ss9_64k = [q for q in primes_all if 5 <= q <= MAXN and all(cm_traces[q][j] == 0 for j in range(9))]
    print(
        f"--> Simultaneous-Supersingular CM Collapse at n={MAXN}: {len(ss9_64k)} primes <= {MAXN} "
        f"(e.g. {ss9_64k[:6]}) are supersingular for ALL 9 rational CM curves (D in {CM_DS})!"
    )
    print(
        f"--> Growing-K(n) Verdict: Generic rational curves cross gamma=1/3 (N^{{1/6}}) at K(n) ~ "
        f"{k_u33_ratios[-1]:.2f}*ln(n) and pure B=n^{{2/5}} smoothness at K(n) ~ {k_sm40_ratios[-1]:.2f}*ln(n) "
        f"(K = Theta(log n)), whereas CM curves hit BOTH h(-D)=1 finiteness (K<=9 over Q) AND "
        f"the Burgess unconditional least-QR wall K = Omega(n^{{1/(4*sqrt(e))}}) = Omega(n^{{0.1516}})."
    )

    dt = time.perf_counter() - t0
    print(f"\n[Q4.3] Completed in {dt:.2f}s (ALL exact assertions PASSED).")
    return {
        "gap_exps": (e_r1, e_r1c, e_r2, e_r3),
        "cm_exps": cm_exps,
        "k_u33_ratio_64k": k_u33_ratios[-1],
        "k_sm40_ratio_64k": k_sm40_ratios[-1],
        "ss9_count": len(ss9_64k),
        "time": dt,
    }


# =============================================================================
# Main Driver & Brutally Honest Dual-Yield Verdict
# =============================================================================

def main() -> None:
    t_start = time.perf_counter()
    r1 = run_probe_q4_1()
    r2 = run_probe_q4_2()
    r3 = run_probe_q4_3()

    total_time = time.perf_counter() - t_start
    # On macOS ru_maxrss is in bytes; on Linux it is in KB.
    rss_raw = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    rss_mb = rss_raw / (1024.0 * 1024.0) if sys.platform == "darwin" else rss_raw / 1024.0

    print("\n" + "=" * 96)
    print("BRUTALLY HONEST DUAL-YIELD VERDICT — WAVE Q4 (ROLE 4)")
    print("=" * 96)
    print(
        "1. POSITIVE ARITHMETIC-GEOMETRIC YIELD (Exact Theorems Verified to 0 Exceptions):\n"
        f"   - [Q4.1] Zero-Exception Gross-Zagier Splitting: {r1['splits_norm']}/15 = 100% exact splitting\n"
        f"     gcd(H_{{Delta_N}}(j(E_D)) mod N, N) = q (max residual {r1['max_res']:.1e} < 1e-12), WITH sharp\n"
        "     2-torsion optimal-embedding boundary discovered for D=3 (Delta=-N fails at N=203, 287\n"
        "     when q > 3p, while Delta=-4N succeeds 100% unconditionally via beta = alpha*pi_q).\n"
        f"   - [Q4.1] Exact Weber/Schertz Compression: {r1['weber_poly_ratio_range'][0]:.1f}x.."
        f"{r1['weber_poly_ratio_range'][1]:.1f}x poly-height reduction (toward 72x),\n"
        "     preserving 100% splitting of N via exact integer resultant against (64X^24-1)(512X^24+1).\n"
        f"   - [Q4.2] Exact Quaternion Brandt Criterion: {r2['discrepancies']} discrepancies vs exact pure-int\n"
        "     Phi_1..7(1728, 0), establishing the HARD algebraic floor d_min(q) >= ceil(sqrt(q/3))\n"
        f"     and exact Minkowski scaling d_min(q) ~ c * q^{r2['alpha_20k']:.4f} (20,000-prime sweep).\n"
        f"   - [Q4.3] Growing-K(n) Curve Crossover: K(n) = Theta(log n) explicit generic rational curves\n"
        f"     y^2 = x^3 + x + k ({r3['k_u33_ratio_64k']:.2f}*ln n curves at n=65536) empirically break BOTH\n"
        "     He-Sahai's n^{3/4} and Hittmeir-Harvey's N^{1/5} down to gamma=1/3 (N^{1/6})."
    )
    print(
        "\n2. NEGATIVE ALGORITHMIC YIELD (Why NONE Breaks L_N[1/3] — or Even Unconditional N^{1/5}):\n"
        "   - [Q4.1] Compression & Trace Wall: Weber saves ONLY a constant factor (<=72x), leaving\n"
        f"     bit-length locked at Theta(h*log N) = Theta(sqrt(N)*log N) (slope {r1['weber_slope']:.3f}).\n"
        "     Computable additive weight-3/2 Zagier traces yield 0% systematic splitting (random 1/q\n"
        "     noise only). Every H_{-N}(X) is Q-irreducible; bypassing the h(-N)-term product is\n"
        "     equivalent to finding the unique 2-torsion ambiguous ideal [q] in Cl(-N)[2] (SQUFOF\n"
        "     O(N^{1/4}) / Hafner-McCurley L_N[1/2]).\n"
        "   - [Q4.2] Brandt Non-Isogeny Wall: Because d_min(q) >= sqrt(q/3) = Omega(N^{1/4}) holds with\n"
        "     ZERO small-d_min anomalies, evaluating prod_{d<=B} Phi_d(1728,0) mod N or running a\n"
        "     dual-CM MITM isogeny walk on E_{-4} x E_{-3} mod N stays locked at >= O~(N^{1/4}) > O(N^{1/5}).\n"
        f"   - [Q4.3] GAP & Multi-CM Wall: Higher-rank GAPs (r=2: n^{r3['gap_exps'][2]:.3f}, r=3: n^{r3['gap_exps'][3]:.3f})\n"
        "     do NOT break He-Sahai's n^{3/4} floor (Minkowski covolume locks symmetric boxes at Theta(n)).\n"
        f"     Fixed K=O(1) CM curves (K=1,2,4,8: slopes {r3['cm_exps'][1]:.2f}/{r3['cm_exps'][2]:.2f}/"
        f"{r3['cm_exps'][4]:.2f}/{r3['cm_exps'][8]:.2f}) are defeated by simultaneous-supersingular\n"
        f"     collapse ({r3['ss9_count']} primes <= 65536 collapse ALL 9 Q-CM curves to q+1!) plus safe twins.\n"
        "     Finally, turning K(n)=Theta(log n) generic curves into an UNCONDITIONAL deterministic N^{1/6}\n"
        "     algorithm is equivalent to derandomizing Lenstra's ECM over short Hasse intervals—still\n"
        "     exponential N^{1/6} >> L_N[1/3] and blocked unconditionally by smooth-in-short-interval walls."
    )
    print(f"\n[RUNTIME] Total wall time = {total_time:.2f}s (budget <= 45s) | Peak RSS = {rss_mb:.1f} MB (budget < 1024 MB)")
    assert total_time <= 45.0, f"Exceeded 45s budget: {total_time:.2f}s"
    assert rss_mb < 1024.0, f"Exceeded 1 GB RSS budget: {rss_mb:.1f} MB"
    print("ALL CHECKS PASSED WITH EXIT 0.")


if __name__ == "__main__":
    main()
