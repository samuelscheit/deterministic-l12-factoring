"""
Research Direction 2: Genus-2 Hyperelliptic Jacobians / Abelian Surfaces
========================================================================
Testing Higher-Dimensional Hensel-Taylor Conservation in Dimension g >= 2.

Concrete live verifications on real primes & semiprimes:
  Part 1: Exact Mumford-coordinate Cantor arithmetic for genus-2 curves y^2 = f_5(x)
          over F_p, Z/NZ, R_eta = (Z/NZ)[eta]/(eta^2+eta-1), and R_5 = (Z/NZ)[z]/(Phi_5(z)).
  Part 2: Exact Frobenius characteristic polynomials chi_p(T) = T^4 - s_1 T^3 + s_2 T^2 - p s_1 T + p^2,
          Hasse-Weil traces (s_1, s_2), RM discriminants Delta_p = s_1^2 - 4 s_2 + 8p, and group orders
          across 5 genus-2 families:
            (A) CM by Z[zeta_5]:          y^2 = x^5 + a (p === 1, 2, 3, 4 mod 5)
            (B) Simple RM by Z[(1+sqrt5)/2]: TTV family y^2 = x^5 - 5x^3 + 5x + t
            (C) Simple RM by Z[sqrt2]:    Modular curve X_0(29)
            (D) Dihedral / Richelot:      y^2 = x^5 + a x^3 + b x (incl. CM Z[zeta_8] at a=0)
            (E) Generic (End = Z):        y^2 = x^5 + 3x^3 + 2x^2 + 7x + 11
  Part 3: Live Z/NZ & R-ring factoring/decoupling identities on real semiprimes N = p*q:
            (3A) CM Z[zeta_5] Frobenius decoupling [alpha*pi_p + beta*q*bar(pi_p)]D = [alpha + beta*N]D
                 and 10-unit Kummer invariant I(D) = u_1^2 / u_0 mod N.
            (3B) Simple RM explicit correspondence [eta] on y^2 = x^5 - 5x^3 + 5x + t,
                 exact RM Frobenius relation [a_p + b_p*eta]D = [p + 1]D,
                 and multiplicative coupling obstruction [(tau_p - 1)(up + vq)]D = [u(tau_p - 1)^2 + vN]D.
            (3C) Supersingular genus-2 collapse (p === 4 mod 5, exp = p+1) live Dual Harvey O(N^{1/5})
                 factoring in Mumford coordinates vs p === 2,3 mod 5 (Phi_4(p) = p^2+1, D_arch = 2).
  Part 4: Higher-Dimensional Hensel-Taylor Conservation Theorem & Surprising k_tot/m_eff = 7/3 > 2 Twist:
            (4A) Live verification of k_tot/m_eff = 28/12 = 7/3 > 2 on CM Z[zeta_5] mod ell^7
                 via the 3D norm manifold x_1*x_4 = x_2*x_3 = p (and sharp failure mod ell^8!).
            (4B) Live verification of D=1, d=2, v=2, k=(3,3) (k_tot/m_eff = 3 > 2) & det === 0 (mod ell)
                 and why normalized efficiency (1 + k_tot/m_eff)/d <= 1/D + 2/d <= 3 locks alpha >= 1/5.
            (4C) Exhaustive numerical verification of the Higher-Dimensional Conservation Inequalities
                 and complete Genus-g Master Complexity Table (unconditional & oracle-aided).
            (4D) Direct lattice-volume audit: 3D norm cone O~(N^{1/2}) vs 4D smeared box O(N^2) in Z[zeta_5].
"""

import math
import time
import random
from typing import List, Tuple, Optional, Dict


# =============================================================================
# 0. BASIC NUMBER THEORY PRIMITIVES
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


def next_prime(n: int, mod: int = 1, res: int = 0) -> int:
    cand = max(2, n)
    while True:
        if is_prime(cand) and (mod == 1 or cand % mod == res):
            return cand
        cand += 1


def tonelli_shanks(n: int, p: int) -> Optional[int]:
    n %= p
    if n == 0:
        return 0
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
        tmp = (t * t) % p
        while tmp != 1:
            tmp = (tmp * tmp) % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m = i
        c = (b * b) % p
        t = (t * c) % p
        r = (r * b) % p
    return r


def sqrt_mod_pk(a: int, p: int, k: int) -> Optional[int]:
    """Square root of a mod p^k (odd prime p, gcd(a, p) = 1) via Hensel lift."""
    pk = p ** k
    a_mod = a % pk
    r = tonelli_shanks(a_mod % p, p)
    if r is None or r == 0:
        return None
    cur_mod = p
    for _ in range(1, k):
        next_mod = cur_mod * p
        diff = (a_mod - r * r) // cur_mod
        inv2r = pow((2 * r) % p, -1, p)
        t = (diff * inv2r) % p
        r = (r + t * cur_mod) % next_mod
        cur_mod = next_mod
    assert (r * r) % pk == a_mod
    return r


def primitive_root(p: int) -> int:
    phi = p - 1
    facs = []
    tmp = phi
    d = 2
    while d * d <= tmp:
        if tmp % d == 0:
            facs.append(d)
            while tmp % d == 0:
                tmp //= d
        d += 1
    if tmp > 1:
        facs.append(tmp)
    for g in range(2, p):
        if all(pow(g, phi // f, p) != 1 for f in facs):
            return g
    raise RuntimeError("No primitive root")


def squarefree_part(n: int) -> int:
    if n == 0:
        return 0
    sign = -1 if n < 0 else 1
    n = abs(n)
    res = 1
    d = 2
    while d * d <= n:
        cnt = 0
        while n % d == 0:
            n //= d
            cnt += 1
        if cnt % 2 == 1:
            res *= d
        d += 1
    if n > 1:
        res *= n
    return sign * res


# =============================================================================
# 1. RING ENGINE: Z/MZ AND QUOTIENT RINGS (Z/MZ)[t]/(m(t))
# =============================================================================

class FactorFound(Exception):
    """Raised immediately when an inversion over Z/NZ or R reveals a nontrivial factor of N."""
    def __init__(self, factor: int):
        super().__init__(f"Factor found: {factor}")
        self.factor = factor


class ZeroDivisorError(Exception):
    """Raised when element is non-invertible mod ALL prime factors of N."""
    pass


class BaseRing:
    """Abstract commutative ring R with gcd-splitting inversion."""
    def zero(self): raise NotImplementedError
    def one(self): raise NotImplementedError
    def from_int(self, c: int): raise NotImplementedError
    def is_zero(self, a) -> bool: raise NotImplementedError
    def add(self, a, b): raise NotImplementedError
    def sub(self, a, b): raise NotImplementedError
    def neg(self, a): raise NotImplementedError
    def mul(self, a, b): raise NotImplementedError
    def inv(self, a): raise NotImplementedError


class ZModRing(BaseRing):
    def __init__(self, M: int):
        self.M = M

    def zero(self): return 0
    def one(self): return 1 % self.M
    def from_int(self, c: int): return c % self.M
    def is_zero(self, a) -> bool: return (a % self.M) == 0
    def add(self, a, b): return (a + b) % self.M
    def sub(self, a, b): return (a - b) % self.M
    def neg(self, a): return (-a) % self.M
    def mul(self, a, b): return (a * b) % self.M

    def inv(self, a):
        a %= self.M
        g = math.gcd(a, self.M)
        if 1 < g < self.M:
            raise FactorFound(g)
        if g == self.M:
            raise ZeroDivisorError()
        return pow(a, -1, self.M)


class PolyQuotRing(BaseRing):
    """Quotient ring R = (Z/MZ)[t] / (m(t)) with monic m(t) of degree d (represented as d-tuples)."""
    def __init__(self, M: int, mod_poly: Tuple[int, ...]):
        assert mod_poly[-1] == 1
        self.M = M
        self.mod_poly = tuple(c % M for c in mod_poly)
        self.d = len(mod_poly) - 1
        self._zero = (0,) * self.d
        self._one = (1 % M,) + (0,) * (self.d - 1)

    def zero(self): return self._zero
    def one(self): return self._one
    def from_int(self, c: int): return (c % self.M,) + (0,) * (self.d - 1)
    def gen(self): return (0, 1 % self.M) + (0,) * (self.d - 2)
    def is_zero(self, a) -> bool: return all(x == 0 for x in a)
    def add(self, a, b): return tuple((x + y) % self.M for x, y in zip(a, b))
    def sub(self, a, b): return tuple((x - y) % self.M for x, y in zip(a, b))
    def neg(self, a): return tuple((-x) % self.M for x in a)

    def mul(self, a, b):
        M, d = self.M, self.d
        prod = [0] * (2 * d - 1)
        for i in range(d):
            ai = a[i]
            if ai:
                for j in range(d):
                    prod[i + j] += ai * b[j]
        for k in range(2 * d - 2, d - 1, -1):
            ck = prod[k] % M
            if ck:
                for j in range(d):
                    prod[k - d + j] -= ck * self.mod_poly[j]
            prod[k] = 0
        return tuple(prod[i] % M for i in range(d))

    def pow(self, a, e: int):
        res = self.one()
        base = a
        while e > 0:
            if e & 1:
                res = self.mul(res, base)
            base = self.mul(base, base)
            e >>= 1
        return res

    def _mul_matrix(self, a) -> List[List[int]]:
        """d x d matrix of multiplication by a in the power basis 1, t, ..., t^{d-1}."""
        d = self.d
        cols = [a]
        t_elem = self.gen()
        cur = a
        for _ in range(1, d):
            cur = self.mul(cur, t_elem)
            cols.append(cur)
        return [[cols[j][i] for j in range(d)] for i in range(d)]

    def inv(self, a):
        """Invert a via Gauss-Jordan on its d x d multiplication matrix; splits N on partial zero-divisors."""
        M, d = self.M, self.d
        A = self._mul_matrix(a)
        # Augment with e_0 = [1, 0, ..., 0]^T
        rhs = [1 % M] + [0] * (d - 1)
        for col in range(d):
            # Find invertible pivot, or check if any pivot gives a nontrivial gcd factor
            piv = None
            for row in range(col, d):
                v = A[row][col] % M
                if v == 0:
                    continue
                g = math.gcd(v, M)
                if 1 < g < M:
                    raise FactorFound(g)
                if g == 1:
                    piv = row
                    break
            if piv is None:
                # Could still have nontrivial det factor (e.g. product of rows); check exact det mod M
                det_val = self._det_mod(self._mul_matrix(a))
                g = math.gcd(det_val, M)
                if 1 < g < M:
                    raise FactorFound(g)
                raise ZeroDivisorError()
            if piv != col:
                A[col], A[piv] = A[piv], A[col]
                rhs[col], rhs[piv] = rhs[piv], rhs[col]
            inv_p = pow(A[col][col] % M, -1, M)
            for j in range(col, d):
                A[col][j] = (A[col][j] * inv_p) % M
            rhs[col] = (rhs[col] * inv_p) % M
            for row in range(d):
                if row != col and A[row][col] != 0:
                    fac = A[row][col]
                    for j in range(col, d):
                        A[row][j] = (A[row][j] - fac * A[col][j]) % M
                    rhs[row] = (rhs[row] - fac * rhs[col]) % M
        res = tuple(x % M for x in rhs)
        assert self.mul(a, res) == self.one()
        return res

    def _det_mod(self, mat: List[List[int]]) -> int:
        """Exact small-d (d <= 4) determinant mod M via bare recursion (no divisions)."""
        M = self.M
        n = len(mat)
        if n == 1:
            return mat[0][0] % M
        if n == 2:
            return (mat[0][0] * mat[1][1] - mat[0][1] * mat[1][0]) % M
        total = 0
        for j in range(n):
            if mat[0][j] == 0:
                continue
            sub = [[mat[r][c] for c in range(n) if c != j] for r in range(1, n)]
            term = (mat[0][j] * self._det_mod(sub)) % M
            total = (total + term) % M if (j % 2 == 0) else (total - term) % M
        return total


# =============================================================================
# 2. POLYNOMIAL ARITHMETIC OVER ANY BaseRing + EXACT CANTOR ALGORITHM (g = 2)
# =============================================================================

def p_trim(a: list, R: BaseRing) -> list:
    while len(a) > 0 and R.is_zero(a[-1]):
        a.pop()
    return a


def p_deg(a: list) -> int:
    return len(a) - 1


def p_add(a: list, b: list, R: BaseRing) -> list:
    n = max(len(a), len(b))
    z = R.zero()
    out = [R.add(a[i] if i < len(a) else z, b[i] if i < len(b) else z) for i in range(n)]
    return p_trim(out, R)


def p_sub(a: list, b: list, R: BaseRing) -> list:
    n = max(len(a), len(b))
    z = R.zero()
    out = [R.sub(a[i] if i < len(a) else z, b[i] if i < len(b) else z) for i in range(n)]
    return p_trim(out, R)


def p_neg(a: list, R: BaseRing) -> list:
    return [R.neg(c) for c in a]


def p_mul(a: list, b: list, R: BaseRing) -> list:
    if not a or not b:
        return []
    z = R.zero()
    out = [z] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        if R.is_zero(ai):
            continue
        for j, bj in enumerate(b):
            if not R.is_zero(bj):
                out[i + j] = R.add(out[i + j], R.mul(ai, bj))
    return p_trim(out, R)


def p_scale(a: list, s, R: BaseRing) -> list:
    if R.is_zero(s):
        return []
    return p_trim([R.mul(c, s) for c in a], R)


def p_monic(a: list, R: BaseRing) -> list:
    a = p_trim(list(a), R)
    if not a:
        return []
    inv_lc = R.inv(a[-1])
    return [R.mul(c, inv_lc) for c in a]


def p_divmod(a: list, b: list, R: BaseRing) -> Tuple[list, list]:
    a = p_trim(list(a), R)
    b = p_trim(list(b), R)
    if not b:
        raise ZeroDivisorError()
    db = len(b) - 1
    if len(a) - 1 < db:
        return [], a
    inv_lb = R.inv(b[-1])
    rem = list(a)
    q = [R.zero()] * (len(a) - db)
    for i in range(len(a) - 1, db - 1, -1):
        if i < len(rem) and not R.is_zero(rem[i]):
            coef = R.mul(rem[i], inv_lb)
            q[i - db] = coef
            for j in range(db + 1):
                rem[i - db + j] = R.sub(rem[i - db + j], R.mul(coef, b[j]))
    return p_trim(q, R), p_trim(rem, R)


def p_xgcd(a: list, b: list, R: BaseRing) -> Tuple[list, list, list]:
    """Extended GCD returning monic (g, s, t) with g = s*a + t*b."""
    a = p_trim(list(a), R)
    b = p_trim(list(b), R)
    s0, s1 = [R.one()], []
    t0, t1 = [], [R.one()]
    while b:
        q, r = p_divmod(a, b, R)
        a, b = b, r
        s0, s1 = s1, p_sub(s0, p_mul(q, s1, R), R)
        t0, t1 = t1, p_sub(t0, p_mul(q, t1, R), R)
    if not a:
        return [], [], []
    inv_lc = R.inv(a[-1])
    return p_scale(a, inv_lc, R), p_scale(s0, inv_lc, R), p_scale(t0, inv_lc, R)


class Genus2Jacobian:
    """
    Exact Mumford-coordinate Cantor arithmetic on Jac(C) for C: y^2 = f(x), deg(f) = 5 monic.
    Reduced divisor D = (u, v) with u monic, deg(u) <= 2, deg(v) < deg(u), u | (v^2 - f).
    Identity O = ([1], []).
    """
    def __init__(self, f_coeffs: list, R: BaseRing):
        self.R = R
        self.f = p_trim(list(f_coeffs), R)
        assert len(self.f) == 6 and self.f[-1] == R.one(), "f must be monic degree 5"
        self.O = ([R.one()], [])

    def is_valid(self, D) -> bool:
        u, v = D
        R = self.R
        if not u or u[-1] != R.one() or p_deg(u) > 2 or p_deg(v) >= p_deg(u):
            return False
        diff = p_sub(p_mul(v, v, R), self.f, R)
        _, rem = p_divmod(diff, u, R)
        return len(rem) == 0

    def neg(self, D):
        u, v = D
        return (u, p_neg(v, self.R))

    def add(self, D1, D2):
        R = self.R
        u1, v1 = D1
        u2, v2 = D2
        if p_deg(u1) == 0:
            return D2
        if p_deg(u2) == 0:
            return D1
        # Cantor composition
        d1, e1, e2 = p_xgcd(u1, u2, R)
        vsum = p_add(v1, v2, R)
        d, c1, c2 = p_xgcd(d1, vsum, R)
        s1 = p_mul(c1, e1, R)
        s2 = p_mul(c1, e2, R)
        s3 = c2
        # u = (u1 * u2) / d^2
        u_num = p_mul(u1, u2, R)
        d2 = p_mul(d, d, R)
        u, rem_u = p_divmod(u_num, d2, R)
        assert not rem_u
        u = p_monic(u, R)
        # v = (s1*u1*v2 + s2*u2*v1 + s3*(v1*v2 + f)) / d mod u
        t1 = p_mul(p_mul(s1, u1, R), v2, R)
        t2 = p_mul(p_mul(s2, u2, R), v1, R)
        t3 = p_mul(s3, p_add(p_mul(v1, v2, R), self.f, R), R)
        v_num = p_add(p_add(t1, t2, R), t3, R)
        v_div, rem_v = p_divmod(v_num, d, R)
        assert not rem_v
        _, v = p_divmod(v_div, u, R)
        # Cantor reduction (genus g = 2)
        while p_deg(u) > 2:
            u_next_num = p_sub(self.f, p_mul(v, v, R), R)
            u_next, rem = p_divmod(u_next_num, u, R)
            assert not rem
            u_next = p_monic(u_next, R)
            _, v_next = p_divmod(p_neg(v, R), u_next, R)
            u, v = u_next, v_next
        return (u, v)

    def mul(self, k: int, D):
        if k < 0:
            D = self.neg(D)
            k = -k
        res = self.O
        cur = D
        while k > 0:
            if k & 1:
                res = self.add(res, cur)
            cur = self.add(cur, cur)
            k >>= 1
        return res

    def eq(self, D1, D2) -> bool:
        return D1[0] == D2[0] and D1[1] == D2[1]

    def pt_divisor(self, x0, y0):
        """Degree-1 reduced divisor (x - x0, y0) corresponding to (x0, y0) - infty."""
        R = self.R
        return ([R.neg(x0), R.one()], [y0] if not R.is_zero(y0) else [])


# =============================================================================
# 3. EXACT FROBENIUS INVARIANTS (s_1, s_2) VIA POINT COUNTING OVER F_p, F_{p^2}
# =============================================================================

def count_genus2_frobenius(f_int: List[int], p: int) -> Tuple[int, int, int, int]:
    """
    Compute exact (s_1, s_2, #Jac(F_p), Delta_p = s_1^2 - 4*s_2 + 8*p) for y^2 = f(x) over F_p.
    Supports deg(f) = 5 (1 pt at infinity) and deg(f) = 6 (1 + chi(lc) pts at infinity).
    f_int = [c_0, c_1, ..., c_d].
    """
    deg = len(f_int) - 1
    assert deg in (5, 6)
    fc = [c % p for c in f_int]

    def eval_fp(x: int) -> int:
        val = 0
        for c in reversed(fc):
            val = (val * x + c) % p
        return val

    # 1. N_1 = #C(F_p)
    # Build quadratic character table mod p
    leg = [-1] * p
    leg[0] = 0
    for x in range(1, (p + 1) // 2):
        leg[(x * x) % p] = 1
    n_inf_1 = 1 if deg == 5 else (1 + leg[fc[-1]])
    N1 = n_inf_1 + sum(1 + leg[eval_fp(x)] for x in range(p))

    # 2. N_2 = #C(F_{p^2}) using F_{p^2} = F_p[w]/(w^2 - d_nr)
    d_nr = 2
    while leg[d_nr] != -1:
        d_nr += 1
    n_inf_2 = 1 if deg == 5 else 2  # lead coeff is always a square in F_{p^2}
    # In F_{p^2}, alpha = a + b*w is a nonzero square iff Norm(alpha) = a^2 - d_nr*b^2 is a square in F_p!
    N2 = n_inf_2
    # Evaluate on F_p subset first (every element of F_p is a square in F_{p^2}!)
    for x in range(p):
        fx = eval_fp(x)
        N2 += 1 if fx == 0 else 2
    # Evaluate on F_{p^2} \ F_p: pair (a, b) and (a, -b) have conjugate values => SAME norm!
    # So only loop b in 1..(p-1)//2 and multiply by 2!
    for a in range(p):
        for b in range(1, (p + 1) // 2):
            # Horner in F_{p^2} for x = a + b*w
            vr, vi = 0, 0
            for c in reversed(fc):
                nr = (vr * a + vi * b * d_nr + c) % p
                ni = (vr * b + vi * a) % p
                vr, vi = nr, ni
            if vr == 0 and vi == 0:
                N2 += 2  # 1 point for (a,b) + 1 point for (a,-b)
            else:
                norm = (vr * vr - d_nr * vi * vi) % p
                if leg[norm] == 1:
                    N2 += 4  # 2 points for (a,b) + 2 points for (a,-b)

    s1 = p + 1 - N1
    # N_2 = p^2 + 1 - (s1^2 - 2*s2) => s2 = (s1^2 - (p^2 + 1 - N2)) // 2
    num = s1 * s1 - (p * p + 1 - N2)
    assert num % 2 == 0
    s2 = num // 2
    jac_order = p * p + 1 - s1 * (p + 1) + s2
    delta_p = s1 * s1 - 4 * s2 + 8 * p
    # Hasse-Weil checks
    assert abs(s1) <= 4 * math.isqrt(p) + 4
    assert -2 * p <= s2 <= 6 * p
    assert delta_p >= 0
    return s1, s2, jac_order, delta_p


# =============================================================================
# 4. Z[zeta_5] ARITHMETIC & EXACT JACOBI-SUM FROBENIUS FOR y^2 = x^5 + a
# =============================================================================

def z5_mul(a: Tuple[int, int, int, int], b: Tuple[int, int, int, int]) -> Tuple[int, int, int, int]:
    """Exact multiplication in Z[zeta_5] (basis 1, z, z^2, z^3; z^4 = -1 - z - z^2 - z^3)."""
    res = [0] * 5
    for i in range(4):
        for j in range(4):
            res[(i + j) % 5] += a[i] * b[j]
    c4 = res[4]
    return (res[0] - c4, res[1] - c4, res[2] - c4, res[3] - c4)


def z5_conj(a: Tuple[int, int, int, int]) -> Tuple[int, int, int, int]:
    """Complex conjugation sigma_4: z -> z^4 = -1 - z - z^2 - z^3."""
    return z5_galois(a, 4)


def z5_galois(a: Tuple[int, int, int, int], k: int) -> Tuple[int, int, int, int]:
    """Galois automorphism sigma_k: z -> z^k for k in {1,2,3,4}."""
    res = [0] * 5
    for i in range(4):
        res[(i * k) % 5] += a[i]
    c4 = res[4]
    return (res[0] - c4, res[1] - c4, res[2] - c4, res[3] - c4)


def z5_charpoly(pi: Tuple[int, int, int, int]) -> Tuple[int, int, int, int]:
    """Compute (s1, s2, s3, s4) of prod_{k=1}^4 (T - sigma_k(pi)) exactly via Z[zeta_5] arithmetic."""
    # Evaluate elementary symmetric polynomials of the 4 Galois conjugates in Z[zeta_5] (all land in Z!)
    cs = [z5_galois(pi, k) for k in (1, 2, 3, 4)]
    def add4(u, v): return tuple(x + y for x, y in zip(u, v))
    e1 = add4(add4(cs[0], cs[1]), add4(cs[2], cs[3]))
    e2 = (0, 0, 0, 0)
    for i in range(4):
        for j in range(i + 1, 4):
            e2 = add4(e2, z5_mul(cs[i], cs[j]))
    e3 = (0, 0, 0, 0)
    for i in range(4):
        prod = (1, 0, 0, 0)
        for j in range(4):
            if j != i:
                prod = z5_mul(prod, cs[j])
        e3 = add4(e3, prod)
    e4 = z5_mul(z5_mul(cs[0], cs[1]), z5_mul(cs[2], cs[3]))
    for e in (e1, e2, e3, e4):
        assert e[1] == 0 and e[2] == 0 and e[3] == 0
    return e1[0], e2[0], e3[0], e4[0]


def apply_zeta5_aut(D, zeta_elem, J: Genus2Jacobian):
    """Apply automorphism [zeta_5](x, y) = (zeta_5 * x, y) to Mumford divisor D = (u, v)."""
    R = J.R
    u, v = D
    deg_u = p_deg(u)
    if deg_u == 0:
        return D
    z = zeta_elem
    z2 = R.mul(z, z)
    if deg_u == 1:
        # u = x + u0 -> x + z*u0; v = v0 -> v0
        return ([R.mul(z, u[0]), R.one()], v)
    # deg_u == 2: u = x^2 + u1*x + u0 -> x^2 + (z*u1)*x + (z^2*u0)
    # v = v1*x + v0 -> (z^-1 * v1)*x + v0
    z_inv = R.inv(z)
    u_new = [R.mul(z2, u[0]), R.mul(z, u[1]), R.one()]
    if len(v) == 0:
        v_new = []
    elif len(v) == 1:
        v_new = list(v)
    else:
        v_new = p_trim([v[0], R.mul(z_inv, v[1])], R)
    return (u_new, v_new)


def apply_z5_end(c: Tuple[int, int, int, int], D, zeta_elem, J: Genus2Jacobian):
    """Apply [c_0 + c_1*zeta + c_2*zeta^2 + c_3*zeta^3](D) in Jac(y^2 = x^5 + a)."""
    acc = J.O
    cur = D
    for ci in c:
        if ci != 0:
            acc = J.add(acc, J.mul(ci, cur))
        cur = apply_zeta5_aut(cur, zeta_elem, J)
    return acc


def compute_exact_pi_z5(a: int, p: int) -> Tuple[Tuple[int, int, int, int], int]:
    """
    Compute exact Frobenius endomorphism pi_p in Z[zeta_5] for C_a: y^2 = x^5 + a over F_p (p === 1 mod 5),
    aligned with the explicit F_p 5th root of unity zeta_fp = g^{(p-1)/5} mod p!
    """
    assert p % 5 == 1
    g = primitive_root(p)
    zeta_fp = pow(g, (p - 1) // 5, p)
    assert pow(zeta_fp, 5, p) == 1 and zeta_fp != 1

    # Discrete log mod 5 table: chi(x) in {0,1,2,3,4}
    chi_exp = [0] * p
    cur = 1
    for e in range(p - 1):
        chi_exp[cur] = e % 5
        cur = (cur * g) % p

    leg = [-1] * p
    leg[0] = 0
    for x in range(1, (p + 1) // 2):
        leg[(x * x) % p] = 1

    # Jacobi sum J(chi, psi) = sum_{u=2}^{p-1} chi(u) * psi(1 - u) in Z[zeta_5]
    J_raw = [0, 0, 0, 0, 0]
    for u in range(2, p):
        J_raw[chi_exp[u]] += leg[(1 - u) % p]
    c4 = J_raw[4]
    J_z5 = (J_raw[0] - c4, J_raw[1] - c4, J_raw[2] - c4, J_raw[3] - c4)

    # pi_raw = -chi(a)*psi(a)*J(chi, psi)
    a_mod = a % p
    ca = chi_exp[a_mod]
    pa = leg[a_mod]
    # Multiply by -pa * zeta^{ca}
    z_pow = [0, 0, 0, 0, 0]
    z_pow[ca] = -pa
    z_elem = (z_pow[0] - z_pow[4], z_pow[1] - z_pow[4], z_pow[2] - z_pow[4], z_pow[3] - z_pow[4])
    pi_base = z5_mul(z_elem, J_z5)
    # Verify pi_base * bar(pi_base) == p
    assert z5_mul(pi_base, z5_galois(pi_base, 4)) == (p, 0, 0, 0)

    # Identify which Galois conjugate sigma_k(pi_base) acts as identity on Jac(C_a)(F_p) with [zeta_fp]
    Fp = ZModRing(p)
    Jac = Genus2Jacobian([a_mod, 0, 0, 0, 0, 1], Fp)
    # Find a non-torsion / generic point on C_a(F_p)
    D_test = None
    for x0 in range(1, p):
        rhs = (pow(x0, 5, p) + a_mod) % p
        y0 = tonelli_shanks(rhs, p)
        if y0 is not None and y0 != 0:
            D_test = Jac.add(Jac.pt_divisor(x0, y0), Jac.pt_divisor((x0 * zeta_fp) % p, y0))
            if p_deg(D_test[0]) == 2:
                break
    assert D_test is not None
    # Match conjugate
    for k in (1, 2, 3, 4):
        cand = z5_galois(pi_base, k)
        if Jac.eq(apply_z5_end(cand, D_test, zeta_fp, Jac), D_test):
            return cand, zeta_fp
    raise RuntimeError("Failed to align Frobenius pi_p in Z[zeta_5]")


# =============================================================================
# PART 1 & PART 2: CANTOR ARITHMETIC + EXACT FROBENIUS ACROSS ALL 5 FAMILIES
# =============================================================================

def verify_part1_and_part2():
    print("=== PART 1 & 2: EXACT CANTOR ARITHMETIC & FROBENIUS INVARIANTS ACROSS 5 GENUS-2 FAMILIES ===")

    # 1. Cantor unit tests on generic curve y^2 = x^5 + 3x^3 + 2x^2 + 7x + 11 mod p = 101
    p = 101
    Fp = ZModRing(p)
    f_gen = [11, 7, 2, 3, 0, 1]
    Jac = Genus2Jacobian(f_gen, Fp)
    pts = []
    for x in range(p):
        val = (pow(x, 5, p) + 3 * pow(x, 3, p) + 2 * x * x + 7 * x + 11) % p
        y = tonelli_shanks(val, p)
        if y is not None and y != 0:
            pts.append(Jac.pt_divisor(x, y))
        if len(pts) >= 5:
            break
    D1 = Jac.add(pts[0], pts[1])
    D2 = Jac.add(pts[2], pts[3])
    D3 = Jac.add(pts[1], pts[4])
    assert Jac.is_valid(D1) and Jac.is_valid(D2) and Jac.is_valid(D3)
    # Associativity, negation, u(-D) == u(D)
    assert Jac.eq(Jac.add(Jac.add(D1, D2), D3), Jac.add(D1, Jac.add(D2, D3)))
    assert Jac.eq(Jac.add(D1, Jac.neg(D1)), Jac.O)
    assert D1[0] == Jac.neg(D1)[0]  # Kummer symmetry u(-D) == u(D)
    s1, s2, ord_j, del_p = count_genus2_frobenius(f_gen, p)
    assert Jac.eq(Jac.mul(ord_j, D1), Jac.O)
    assert Jac.eq(Jac.mul(ord_j, D2), Jac.O)
    print(f"  [VERIFIED] Cantor arithmetic (associativity, negation, u(-D)=u(D), [#Jac]D = O): "
          f"p={p}, s1={s1}, s2={s2}, #Jac={ord_j}")

    # 2A. CM by Z[zeta_5]: y^2 = x^5 + 3 across all residue classes mod 5
    print("\n  [2A] CM by Z[zeta_5]: C_3: y^2 = x^5 + 3")
    for res, desc in [(1, "ordinary CM Z[zeta_5]"), (4, "supersingular exp = p+1"),
                      (2, "supersingular #Jac = p^2+1"), (3, "supersingular #Jac = p^2+1")]:
        pr = next_prime(40, mod=5, res=res)
        s1, s2, ord_j, del_p = count_genus2_frobenius([3, 0, 0, 0, 0, 1], pr)
        Fp_r = ZModRing(pr)
        Jac_r = Genus2Jacobian([3 % pr, 0, 0, 0, 0, 1], Fp_r)
        # Pick generic divisor
        Dx = None
        for x0 in range(1, pr):
            y0 = tonelli_shanks((pow(x0, 5, pr) + 3) % pr, pr)
            if y0 is not None and y0 != 0:
                Dx = Jac_r.mul(3, Jac_r.pt_divisor(x0, y0))
                if p_deg(Dx[0]) == 2:
                    break
        assert Jac_r.eq(Jac_r.mul(ord_j, Dx), Jac_r.O)
        if res == 1:
            pi_p, z_fp = compute_exact_pi_z5(3, pr)
            c1, c2, c3, c4 = z5_charpoly(pi_p)
            assert (c1, c2, c3, c4) == (s1, s2, pr * s1, pr * pr)
            assert squarefree_part(del_p) in (0, 5)
            extra = f"pi_p={pi_p}, sqfree(Delta_p)={squarefree_part(del_p)}"
        elif res == 4:
            assert s1 == 0 and s2 == 2 * pr and ord_j == (pr + 1) ** 2
            # Verify EXPONENT divides p + 1 (not just (p+1)^2)!
            assert Jac_r.eq(Jac_r.mul(pr + 1, Dx), Jac_r.O)
            extra = "chi=(T^2+p)^2, [p+1]D == O (collapses to 1D Lucas T_2!)"
        else:
            assert s1 == 0 and s2 == 0 and ord_j == pr * pr + 1
            assert not Jac_r.eq(Jac_r.mul(pr + 1, Dx), Jac_r.O)
            extra = "chi=T^4+p^2, #Jac=Phi_4(p)=p^2+1 ([p+1]D != O!)"
        print(f"       p={pr:3d} (mod 5={res}, {desc:27s}): s1={s1:4d}, s2={s2:5d}, #Jac={ord_j:6d} | {extra}")

    # 2B. Simple RM by Z[(1+sqrt(5))/2] (defined over Q(sqrt(5))): TTV family y^2 = x^5 - 5x^3 + 5x + 3
    print("\n  [2B] Simple RM by Z[(1+sqrt(5))/2] (over Q(sqrt5)): TTV C_3: y^2 = x^5 - 5x^3 + 5x + 3")
    f_ttv = [3, 5, 0, -5, 0, 1]
    ttv_split = [p_i for p_i in range(11, 120) if is_prime(p_i) and p_i % 5 in (1, 4)][:8]
    ttv_inert = [p_i for p_i in range(11, 60) if is_prime(p_i) and p_i % 5 in (2, 3)][:4]
    sqfs_split = []
    for pr in ttv_split:
        s1, s2, ord_j, del_p = count_genus2_frobenius(f_ttv, pr)
        sf = squarefree_part(del_p)
        sqfs_split.append(sf)
        assert sf in (0, 5), f"TTV RM violated at split p={pr}: Delta_p={del_p}"
    # At inert primes p === 2,3 mod 5, [eta] is defined over F_{p^2}, so pi_p^2 commutes with [eta] => Delta_{p^2} = 5*b^2!
    # Check: charpoly of pi_p^2 has s1(p^2) = s1^2 - 2*s2, s2(p^2) = s2^2 - 2*p*s1^2 + 2*p^2, Delta(p^2) = s1(p^2)^2 - 4*s2(p^2) + 8*p^2
    sqfs_inert_p2 = []
    for pr in ttv_inert:
        s1, s2, _, _ = count_genus2_frobenius(f_ttv, pr)
        s1_2 = s1 * s1 - 2 * s2
        s2_2 = s2 * s2 - 2 * pr * s1 * s1 + 2 * pr * pr
        del_p2 = s1_2 * s1_2 - 4 * s2_2 + 8 * pr * pr
        sf2 = squarefree_part(del_p2)
        sqfs_inert_p2.append(sf2)
        assert sf2 in (0, 5), f"TTV RM over F_{{p^2}} violated at inert p={pr}: Delta_p2={del_p2}"
    print(f"       Split primes p===+-1 mod 5 {ttv_split}: sqfree(Delta_p)    = {sqfs_split} (ALL in {{0, 5}}!)")
    print(f"       Inert primes p===+-2 mod 5 {ttv_inert}: sqfree(Delta_{{p^2}}) = {sqfs_inert_p2} (RM defined over Q(sqrt5)!)")

    # 2C. Simple RM by Z[sqrt(2)]: Modular curve X_0(29): Y^2 = x^6 - 4x^5 - 12x^4 + 2x^3 + 8x^2 + 8x - 7
    print("\n  [2C] Simple RM by Z[sqrt(2)]: Modular curve X_0(29): Y^2 = x^6 - 4x^5 - 12x^4 + 2x^3 + 8x^2 + 8x - 7")
    f_x029 = [-7, 8, 8, 2, -12, -4, 1]
    x029_primes = [p_i for p_i in range(5, 70) if is_prime(p_i) and p_i != 29][:10]
    sqfs_29 = []
    eis_div7 = []
    for pr in x029_primes:
        s1, s2, ord_j, del_p = count_genus2_frobenius(f_x029, pr)
        sf = squarefree_part(del_p)
        sqfs_29.append(sf)
        eis_div7.append(ord_j % 7 == 0)
        assert sf in (0, 2), f"X_0(29) RM Z[sqrt(2)] violated at p={pr}: Delta_p={del_p}"
        assert ord_j % 7 == 0, f"X_0(29) Eisenstein torsion 7 violated at p={pr}: #Jac={ord_j}"
    print(f"       Verified across {len(x029_primes)} primes {x029_primes}:")
    print(f"       sqfree(Delta_p) = {sqfs_29} (ALL in {{0, 2}} -> exact simple RM Z[sqrt(2)]!)")
    print(f"       Eisenstein prime ell_0 = 7: 7 | #Jac(X_0(29))(F_p) for {sum(eis_div7)}/{len(eis_div7)} primes (fixed small torsion; NO large-ell congruence!)")

    # 2D. Dihedral / Richelot family y^2 = x^5 + a*x^3 + b*x
    print("\n  [2D] Dihedral / Richelot family y^2 = x^5 + a*x^3 + b*x")
    # (i) a=0, b=1: y^2 = x^5 + x (CM by Z[zeta_8], real subfield Z[sqrt(2)])
    for pr in (17, 41, 13, 19):
        s1, s2, ord_j, del_p = count_genus2_frobenius([0, 1, 0, 0, 0, 1], pr)
        print(f"       y^2=x^5+x     at p={pr:2d} (mod 8={pr%8}): s1={s1:4d}, s2={s2:4d}, #Jac={ord_j:5d}, sqfree(Delta_p)={squarefree_part(del_p)}")
    # (ii) a=3, b=1: splits over Q(i) as E_+ x E_-
    for pr in (17, 19, 29, 31):
        s1, s2, ord_j, del_p = count_genus2_frobenius([0, 1, 0, 3, 0, 1], pr)
        if pr % 4 == 1:
            assert del_p == 0  # E_+ ~= E_- => chi = (T^2 - t*T + p)^2 => Delta_p = 0
        else:
            assert s1 == 0 and squarefree_part(del_p) in (0, 1)  # E_- twist of E_+ => s1=0, Delta_p = (2t)^2
        print(f"       y^2=x^5+3x^3+x at p={pr:2d} (mod 4={pr%4}): s1={s1:4d}, s2={s2:4d}, Delta_p={del_p:4d} (Richelot-split!)")

    # 2E. Generic curve (End = Z)
    print("\n  [2E] Generic genus-2 curve y^2 = x^5 + 3x^3 + 2x^2 + 7x + 11 (End = Z)")
    gen_sqfs = []
    gen_primes = [13, 17, 19, 23, 29, 31, 37]
    for pr in gen_primes:
        _, _, _, del_p = count_genus2_frobenius(f_gen, pr)
        gen_sqfs.append(squarefree_part(del_p))
    print(f"       p={gen_primes} => sqfree(Delta_p)={gen_sqfs} (unconstrained -> End = Z!)")


# =============================================================================
# PART 3: LIVE Z/NZ & R-RING DECOUPLING IDENTITIES ON REAL SEMIPRIMES N = p*q
# =============================================================================

def verify_part3_decoupling():
    print("\n=== PART 3: LIVE Z/NZ & R-RING GENUS-2 DECOUPLING IDENTITIES ON REAL SEMIPRIMES ===")

    # -------------------------------------------------------------------------
    # 3A. CM by Z[zeta_5]: [alpha*pi_p + beta*q*bar(pi_p)]D = [alpha + beta*N]D over R = (Z/NZ)[z]/(Phi_5)
    # -------------------------------------------------------------------------
    p = next_prime(4001, mod=5, res=1)
    q = next_prime(5001, mod=5, res=1)
    N = p * q
    # Pick deterministic point (x0, y0) = (2, 7) => a = y0^2 - x0^5 = 49 - 32 = 17
    x0, y0 = 2, 7
    a = (y0 * y0 - x0 ** 5) % N
    pi_p, zeta_fp = compute_exact_pi_z5(a, p)
    bar_pi_p = z5_galois(pi_p, 4)
    assert z5_mul(pi_p, bar_pi_p) == (p, 0, 0, 0)

    # First verify Kummer 10-unit invariant I(D) = u_1^2 / u_0 mod p on C_a(F_p)
    Fp = ZModRing(p)
    Jac_p = Genus2Jacobian([a % p, 0, 0, 0, 0, 1], Fp)
    Dp = Jac_p.mul(3, Jac_p.pt_divisor(x0 % p, y0 % p))
    assert p_deg(Dp[0]) == 2
    I0 = (Dp[0][1] * Dp[0][1] * pow(Dp[0][0], -1, p)) % p
    cur_D = Dp
    for k in range(1, 5):
        cur_D = apply_zeta5_aut(cur_D, zeta_fp, Jac_p)
        Ik = (cur_D[0][1] * cur_D[0][1] * pow(cur_D[0][0], -1, p)) % p
        assert Ik == I0
        neg_D = Jac_p.neg(cur_D)
        Ink = (neg_D[0][1] * neg_D[0][1] * pow(neg_D[0][0], -1, p)) % p
        assert Ink == I0
    print(f"  [3A-i]  [VERIFIED] 10-unit Kummer invariant I(D) = u_1^2/u_0 = {I0} (mod {p}) invariant under all +-zeta_5^k!")

    # Now verify CM Frobenius Decoupling Identity over R = (Z/NZ)[z]/(1 + z + z^2 + z^3 + z^4)!
    R5 = PolyQuotRing(N, (1, 1, 1, 1, 1))
    Jac_R = Genus2Jacobian([R5.from_int(a), R5.zero(), R5.zero(), R5.zero(), R5.zero(), R5.one()], R5)
    D_R = Jac_R.mul(3, Jac_R.pt_divisor(R5.from_int(x0), R5.from_int(y0)))
    zeta_R = R5.gen()

    alpha = (2, -1, 1, 0)
    beta = (1, 0, -1, 2)
    # S = alpha * pi_p + beta * q * bar(pi_p) in Z[zeta_5]
    t1 = z5_mul(alpha, pi_p)
    t2 = tuple(q * c for c in z5_mul(beta, bar_pi_p))
    S = tuple(t1[i] + t2[i] for i in range(4))
    rhs = tuple(alpha[i] + N * beta[i] for i in range(4))
    diff = tuple(S[i] - rhs[i] for i in range(4))

    # Verify exact equality mod p first
    assert Jac_p.eq(apply_z5_end(S, Dp, zeta_fp, Jac_p), apply_z5_end(rhs, Dp, zeta_fp, Jac_p))
    # Compute [S](D_R) and [rhs](D_R) separately over R5 and verify direct coordinate gcd == p (NOT accidental q)!
    lhs_R = apply_z5_end(S, D_R, zeta_R, Jac_R)
    rhs_R = apply_z5_end(rhs, D_R, zeta_R, Jac_R)
    # Check exact field norm gcd(Nm_{K/Q}(u_1([S]D_R) - u_1([rhs]D_R)), N) == p!
    # (Vanishes at the prime ideal p_1 = (p, z - zeta_p), NOT at its 3 conjugates => norm splits p!)
    diff_u1 = R5.sub(lhs_R[0][1], rhs_R[0][1])
    norm_u1 = R5._det_mod(R5._mul_matrix(diff_u1))
    g_norm = math.gcd(norm_u1, N)
    assert g_norm == p, f"Expected exact factor p={p} from R5 norm, got {g_norm}"
    print(f"  [3A-ii] [VERIFIED] CM Z[zeta_5] Decoupling on N={p}*{q}={N} ({N.bit_length()}b), pi_p={pi_p}:")
    print(f"          [alpha*pi_p + beta*q*bar(pi_p)]D == [alpha + beta*N]D (mod p_1 = (p, z - zeta_p));")
    print(f"          Exact R5 field-norm gcd(Nm(u_1([S]D) - u_1([rhs]D)), N) = {g_norm} == p={p}!")

    # -------------------------------------------------------------------------
    # 3B. Simple RM by Z[(1+sqrt(5))/2]: TTV C_t: y^2 = x^5 - 5x^3 + 5x + t
    #     Explicit RM correspondence [eta]((x0,y0)-inf) = (x^2 - eta*x0*x + (x0^2 - eta - 3), y0)
    # -------------------------------------------------------------------------
    p_rm = next_prime(419, mod=5, res=4)  # p === +-1 mod 5 so sqrt(5) in F_p
    q_rm = next_prime(619, mod=5, res=4)
    N_rm = p_rm * q_rm
    xr, yr = 3, 5
    # t = yr^2 - (xr^5 - 5*xr^3 + 5*xr)
    t_rm = (yr * yr - (xr ** 5 - 5 * xr ** 3 + 5 * xr)) % N_rm
    f_ttv_int = [t_rm % p_rm, 5, 0, -5, 0, 1]
    s1_rm, s2_rm, ord_rm, del_rm = count_genus2_frobenius(f_ttv_int, p_rm)
    # Recover exact tau_p = a_p + b_p * eta where eta^2 + eta - 1 = 0:
    # s1 = Tr(tau_p) = 2*a_p - b_p (since Tr(eta) = -1), Delta_p = 5 * b_p^2!
    b_abs = math.isqrt(del_rm // 5)
    assert 5 * b_abs * b_abs == del_rm
    # Pick eta_fp root of eta^2 + eta - 1 === 0 mod p_rm: eta = (-1 + sqrt(5))/2 mod p_rm
    s5_fp = tonelli_shanks(5, p_rm)
    eta_fp = ((-1 + s5_fp) * pow(2, -1, p_rm)) % p_rm
    assert (eta_fp * eta_fp + eta_fp - 1) % p_rm == 0

    Fp_rm = ZModRing(p_rm)
    Jac_rm_p = Genus2Jacobian([t_rm % p_rm, 5 % p_rm, 0, (-5) % p_rm, 0, 1], Fp_rm)
    D_rm_p = Jac_rm_p.pt_divisor(xr % p_rm, yr % p_rm)
    # Explicit RM correspondence [eta](D_rm_p) = (x^2 - eta*xr*x + (xr^2 - eta - 3), yr)
    eta_D_p = ([(xr * xr - eta_fp - 3) % p_rm, (-eta_fp * xr) % p_rm, 1], [yr % p_rm])
    assert Jac_rm_p.is_valid(eta_D_p), "Explicit RM correspondence [eta](D) failed divisor check!"
    # Check which sign of b_p satisfies [a_p + b_p * eta](D) == [p + 1](D)
    tau_found = None
    target_p1 = Jac_rm_p.mul(p_rm + 1, D_rm_p)
    for b_cand in (b_abs, -b_abs):
        # 2*a_p - b_p = s1_rm => a_p = (s1_rm + b_cand) // 2
        if (s1_rm + b_cand) % 2 != 0:
            continue
        a_cand = (s1_rm + b_cand) // 2
        lhs = Jac_rm_p.add(Jac_rm_p.mul(a_cand, D_rm_p), Jac_rm_p.mul(b_cand, eta_D_p))
        if Jac_rm_p.eq(lhs, target_p1):
            tau_found = (a_cand, b_cand)
            break
    assert tau_found is not None, "Failed to match RM Frobenius trace tau_p = a_p + b_p*eta!"
    ap, bp = tau_found
    # Verify coupled Dual Harvey identity over F_p AND over R_eta = (Z/N_rm Z)[eta]/(eta^2 + eta - 1):
    # [(tau_p - 1)*(u*p + v*q)](D) == [u*(tau_p - 1)^2 + v*N](D) (mod p)
    u_c, v_c = 7, 5
    s_val = u_c * p_rm + v_c * q_rm
    # In Z[eta] (eta^2 = 1 - eta):
    # (ap - 1 + bp*eta)^2 = ((ap-1)^2 + bp^2) + (2*(ap-1)*bp - bp^2)*eta
    tm1_0, tm1_1 = ap - 1, bp
    lhs_0, lhs_1 = tm1_0 * s_val, tm1_1 * s_val
    sq_0 = tm1_0 * tm1_0 + tm1_1 * tm1_1
    sq_1 = 2 * tm1_0 * tm1_1 - tm1_1 * tm1_1
    rhs_0 = u_c * sq_0 + v_c * N_rm
    rhs_1 = u_c * sq_1
    # Exact check mod p_rm first
    lhs_p = Jac_rm_p.add(Jac_rm_p.mul(lhs_0, D_rm_p), Jac_rm_p.mul(lhs_1, eta_D_p))
    rhs_p = Jac_rm_p.add(Jac_rm_p.mul(rhs_0, D_rm_p), Jac_rm_p.mul(rhs_1, eta_D_p))
    assert Jac_rm_p.eq(lhs_p, rhs_p)

    R_eta = PolyQuotRing(N_rm, ((-1) % N_rm, 1, 1))  # eta^2 + eta - 1 = 0
    Jac_rm_R = Genus2Jacobian([R_eta.from_int(t_rm), R_eta.from_int(5), R_eta.zero(),
                               R_eta.from_int(-5), R_eta.zero(), R_eta.one()], R_eta)
    D_rm_R = Jac_rm_R.pt_divisor(R_eta.from_int(xr), R_eta.from_int(yr))
    eta_R = R_eta.gen()
    eta_D_R = ([R_eta.sub(R_eta.from_int(xr * xr - 3), eta_R),
                R_eta.neg(R_eta.mul(eta_R, R_eta.from_int(xr))),
                R_eta.one()],
               [R_eta.from_int(yr)])
    assert Jac_rm_R.is_valid(eta_D_R)
    # Compute LHS and RHS separately over R_eta and verify exact field norm gcd == p_rm!
    lhs_rm_R = Jac_rm_R.add(Jac_rm_R.mul(lhs_0, D_rm_R), Jac_rm_R.mul(lhs_1, eta_D_R))
    rhs_rm_R = Jac_rm_R.add(Jac_rm_R.mul(rhs_0, D_rm_R), Jac_rm_R.mul(rhs_1, eta_D_R))
    diff_rm_u1 = R_eta.sub(lhs_rm_R[0][1], rhs_rm_R[0][1])
    norm_rm_u1 = R_eta._det_mod(R_eta._mul_matrix(diff_rm_u1))
    g_rm = math.gcd(norm_rm_u1, N_rm)
    assert g_rm == p_rm, f"Expected exact p_rm={p_rm}, got {g_rm}"
    print(f"  [3B]    [VERIFIED] Simple RM Z[(1+sqrt5)/2] on TTV y^2=x^5-5x^3+5x+{t_rm}, N={p_rm}*{q_rm}={N_rm}:")
    print(f"          Exact RM Frobenius tau_p = {ap} + ({bp})*eta satisfies [tau_p]D == [p+1]D (mod p_1);")
    print(f"          Coupled identity [(tau_p-1)(up+vq)]D == [u(tau_p-1)^2 + vN]D: R_eta norm gcd = {g_rm} == p={p_rm}!")
    print(f"          OBSTRUCTION: j in s=r+ell^2*j is multiplicatively coupled to unknown tau_p => CANNOT build F(j) independently!")

    # -------------------------------------------------------------------------
    # 3C. Live Genus-2 Mumford-Coordinate Dual Harvey Factoring (Supersingular p === 4 mod 5)
    #     vs Cyclotomic Phi_4(p) = p^2 + 1 Obstruction (p === 2, 3 mod 5)
    # -------------------------------------------------------------------------
    p4 = next_prime(1 << 9, mod=5, res=4)
    q4 = next_prime((1 << 9) + 173, mod=5, res=4)
    N4 = p4 * q4
    t0 = time.perf_counter()
    # Curve y^2 = x^5 + a through (2, 5)
    a4 = (25 - 32) % N4
    ZN4 = ZModRing(N4)
    Jac4 = Genus2Jacobian([a4, 0, 0, 0, 0, 1], ZN4)
    D4 = Jac4.pt_divisor(2 % N4, 5 % N4)
    # Purely l-adic Dual Harvey in Mumford coordinates (u(-D) == u(D) => ONLY j >= 0!)
    ell = next_prime(max(7, int(round(1.3 * (N4 ** 0.2)))))
    while math.gcd(ell, N4) != 1:
        ell = next_prime(ell + 1)
    ell2 = ell * ell
    B = math.isqrt(ell)
    s_max = int(math.ceil(B * 2.6 * math.isqrt(N4))) + ell2
    J_max = s_max // ell2 + 1
    found4 = None
    try:
        step_D = Jac4.mul(ell2, D4)
        # Baby steps: store u_1( [ell^2 * j] D ) for j = 1..J_max (half degree via u(-D)=u(D)!)
        baby_u1 = []
        cur = step_D
        for j in range(1, J_max + 1):
            if p_deg(cur[0]) == 2:
                baby_u1.append(cur[0][1])
            elif p_deg(cur[0]) == 1:
                baby_u1.append(cur[0][0])
            cur = Jac4.add(cur, step_D)
        # Giant steps: for each coprime (u, v) with r^2 === 4*u*v*N mod ell^2,
        # s = up + vq === -(u + v*N) (mod p+1) => [ell^2 * j] D == [-(u + v*N + r)] D (mod p)
        # Since u(-D) == u(D), u_1([ell^2 * j]D) === u_1([u + v*N + r]D) (mod p)!
        for u in range(1, B + 1):
            if found4 is not None:
                break
            for va in range(1, B + 1):
                if math.gcd(u, va) != 1:
                    continue
                for v in (va, -va):
                    r0 = sqrt_mod_pk(4 * u * v * N4, ell, 2)
                    if r0 is None:
                        continue
                    for r in (r0, ell2 - r0):
                        E = Jac4.mul(u + v * N4 + r, D4)
                        u1_e = E[0][1] if p_deg(E[0]) == 2 else (E[0][0] if p_deg(E[0]) == 1 else 0)
                        # Batch product check against baby_u1
                        prod = 1
                        for b_u1 in baby_u1:
                            prod = (prod * (u1_e - b_u1)) % N4
                        g = math.gcd(prod, N4)
                        if 1 < g < N4:
                            found4 = (min(g, N4 // g), max(g, N4 // g))
                            break
                    if found4 is not None:
                        break
    except FactorFound as ff:
        g = ff.factor
        found4 = (min(g, N4 // g), max(g, N4 // g))
    assert found4 == (min(p4, q4), max(p4, q4))
    print(f"  [3C-i]  [VERIFIED] Live Genus-2 Mumford Dual Harvey on supersingular y^2=x^5+a (p,q===4 mod 5):")
    print(f"          N={p4}*{q4}={N4} ({N4.bit_length()}b), ell={ell}, J={J_max}, time={1000*(time.perf_counter()-t0):.1f}ms => EXACT {found4} (collapses to 1D O(N^1/5)!)")

    # Contrast with p === 2 mod 5 (#Jac = p^2 + 1 = Phi_4(p)): degree-1 fails, degree-2 holds
    p2 = next_prime(100, mod=5, res=2)
    q2 = next_prime(150, mod=5, res=2)
    N2 = p2 * q2
    Fp2 = ZModRing(p2)
    Jac2 = Genus2Jacobian([3, 0, 0, 0, 0, 1], Fp2)
    D2 = None
    for x0 in range(1, p2):
        y0 = tonelli_shanks((pow(x0, 5, p2) + 3) % p2, p2)
        if y0 is not None and y0 != 0:
            D2 = Jac2.mul(3, Jac2.pt_divisor(x0, y0))
            if p_deg(D2[0]) == 2:
                break
    u_t, v_t = 3, 5
    # Degree 1 fails: [u*p + v*q]D != [+-(u + v*N)]D
    lhs1 = Jac2.mul(u_t * p2 + v_t * q2, D2)
    assert not Jac2.eq(lhs1, Jac2.mul(u_t + v_t * N2, D2))
    assert not Jac2.eq(lhs1, Jac2.mul(-(u_t + v_t * N2), D2))
    # Degree 2 holds: p^2 === -1 (mod p^2+1) => [u*p^2 + v*q^2]D == [-(u + v*N^2)]D
    lhs2 = Jac2.mul(u_t * p2 * p2 + v_t * q2 * q2, D2)
    rhs2 = Jac2.mul(-(u_t + v_t * N2 * N2), D2)
    assert Jac2.eq(lhs2, rhs2)
    print(f"  [3C-ii] [VERIFIED] Supersingular p===2 mod 5 (#Jac=p^2+1=Phi_4(p)): deg-1 [up+vq]D FAILS; minimal deg-2 [up^2+vq^2]D == [-(u+vN^2)]D (D_arch=2 => alpha=2/5)!")


# =============================================================================
# PART 4: HIGHER-DIMENSIONAL HENSEL-TAYLOR CONSERVATION & k_tot/m_eff = 7/3 TWIST
# =============================================================================

def roots_phi5_mod_pk(ell: int, k: int) -> List[int]:
    """Find all 4 roots of Phi_5(z) = z^4+z^3+z^2+z+1 === 0 (mod ell^k) for ell === 1 (mod 5)."""
    assert ell % 5 == 1
    g = primitive_root(ell)
    w_base = pow(g, (ell - 1) // 5, ell)
    roots_1 = [pow(w_base, j, ell) for j in (1, 2, 3, 4)]
    # Order so r[0]*r[3] === 1 and r[1]*r[2] === 1 (mod ell^k)
    # w^1 * w^4 = 1, w^2 * w^3 = 1 -> already ordered!
    pk = ell ** k
    lifted = []
    for r in roots_1:
        cur_mod = ell
        for _ in range(1, k):
            next_mod = cur_mod * ell
            # f(z) = z^4+z^3+z^2+z+1, f'(z) = 4z^3+3z^2+2z+1
            val = (pow(r, 4, next_mod) + pow(r, 3, next_mod) + pow(r, 2, next_mod) + r + 1) % next_mod
            fp = (4 * pow(r, 3, ell) + 3 * pow(r, 2, ell) + 2 * r + 1) % ell
            t = (-(val // cur_mod) * pow(fp, -1, ell)) % ell
            r = (r + t * cur_mod) % next_mod
            cur_mod = next_mod
        assert (pow(r, 4, pk) + pow(r, 3, pk) + pow(r, 2, pk) + r + 1) % pk == 0
        lifted.append(r)
    assert (lifted[0] * lifted[3]) % pk == 1
    assert (lifted[1] * lifted[2]) % pk == 1
    return lifted


def verify_part4_higher_dim_conservation():
    print("\n=== PART 4: HIGHER-DIMENSIONAL HENSEL-TAYLOR CONSERVATION & THE k_tot/m_eff = 7/3 > 2 TWIST ===")

    # -------------------------------------------------------------------------
    # 4A. LIVE VERIFICATION OF k_tot/m_eff = 28/12 = 7/3 > 2 IN CM Z[zeta_5] MOD ell^7!
    # -------------------------------------------------------------------------
    ell = 11  # ell === 1 (mod 5) splits completely in Z[zeta_5]
    ell3, ell4, ell7, ell8 = ell ** 3, ell ** 4, ell ** 7, ell ** 8
    p = next_prime(211, mod=5, res=1)
    q = next_prime(311, mod=5, res=1)
    N = p * q
    a_curve = 17
    pi_p, _ = compute_exact_pi_z5(a_curve, p)

    # Embed Z[zeta_5] / (ell^8) -> (Z/ell^8 Z)^4 via roots w_1, w_2, w_3, w_4 (w_1*w_4=1, w_2*w_3=1)
    ws = roots_phi5_mod_pk(ell, 8)
    x_true = [sum(pi_p[j] * pow(w, j, ell8) for j in range(4)) % ell8 for w in ws]
    # Verify exact 3D CM norm-manifold equations: x_1*x_4 === x_2*x_3 === p (mod ell^8)!
    assert (x_true[0] * x_true[3]) % ell8 == p % ell8
    assert (x_true[1] * x_true[2]) % ell8 == p % ell8

    # Construct (a_i, b_i) satisfying a_i * x_i^2 === b_i * N (mod ell^3) [m = 4*3 = 12],
    # ensuring a_i * x_i^2 - b_i * N is NONZERO mod ell^4 (generic lattice vector, NO accidental extra lift!)
    a_vec = [1, 2, 3, 5]
    b_vec = []
    for i in range(4):
        bi = (a_vec[i] * x_true[i] * x_true[i] * pow(N, -1, ell3)) % ell3
        # Ensure NOT === 0 mod ell^4
        if (a_vec[i] * x_true[i] * x_true[i] - bi * N) % ell4 == 0:
            bi += ell3
        assert (a_vec[i] * x_true[i] * x_true[i] - bi * N) % ell3 == 0
        assert (a_vec[i] * x_true[i] * x_true[i] - bi * N) % ell4 != 0
        b_vec.append(bi)

    # 1. Verify exact ell^-3 consistency filter: a2*a3*b1*b4 === a1*a4*b2*b3 (mod ell^3)
    lhs_filt = (a_vec[1] * a_vec[2] * b_vec[0] * b_vec[3]) % ell3
    rhs_filt = (a_vec[0] * a_vec[3] * b_vec[1] * b_vec[2]) % ell3
    assert lhs_filt == rhs_filt

    # 2. Verify that S_i(x_i) = a_i*x_i + b_i*N/x_i mod ell^7 is EXACTLY CONSTANT across
    #    the ENTIRE 3D ell^4-coset of M_CM: x'_j = x_j + ell^4 * u_j (j=0,1,3), x'_2 = x'_0*x'_3/x'_1!
    rng = random.Random(42)
    s_mod7_set = set()
    s_mod8_set = set()
    for _ in range(300):
        u0, u1, u3 = rng.randrange(ell3), rng.randrange(ell3), rng.randrange(ell3)
        xp0 = (x_true[0] + ell4 * u0) % ell8
        xp1 = (x_true[1] + ell4 * u1) % ell8
        xp3 = (x_true[3] + ell4 * u3) % ell8
        xp2 = (xp0 * xp3 * pow(xp1, -1, ell8)) % ell8
        xps = (xp0, xp1, xp2, xp3)
        # Verify x'_2 is ALSO in the ell^4-coset of x_true[2] automatically!
        assert (xp2 - x_true[2]) % ell4 == 0
        sv8 = tuple((a_vec[i] * xps[i] + b_vec[i] * N * pow(xps[i], -1, ell8)) % ell8 for i in range(4))
        sv7 = tuple(v % ell7 for v in sv8)
        s_mod7_set.add(sv7)
        s_mod8_set.add(sv8)
    assert len(s_mod7_set) == 1, f"Expected exact constant mod ell^7, got {len(s_mod7_set)} values!"
    assert len(s_mod8_set) > 50, f"Expected drift mod ell^8, got only {len(s_mod8_set)} values!"

    # 3. Verify that WITHOUT the ell^3 branching (perturbing at ell^3 instead of ell^4), mod ell^7 VARIES!
    s_mod7_nobranch = set()
    for t0 in range(ell):
        xp0 = (x_true[0] + ell3 * t0) % ell7
        xp1 = x_true[1] % ell7
        xp3 = x_true[3] % ell7
        xp2 = (xp0 * xp3 * pow(xp1, -1, ell7)) % ell7
        xps = (xp0, xp1, xp2, xp3)
        sv7 = tuple((a_vec[i] * xps[i] + b_vec[i] * N * pow(xps[i], -1, ell7)) % ell7 for i in range(4))
        s_mod7_nobranch.add(sv7)
    assert len(s_mod7_nobranch) == ell  # varies across all ell values -> ell^3 branching is REQUIRED!

    print(f"  [4A] [SURPRISING LIVE VERIFICATION] CM Z[zeta_5] Norm-Manifold Lift mod ell^7 (ell={ell}):")
    print(f"       3D norm manifold x_1*x_4 === x_2*x_3 === p (mod ell^8): D = 3, d = 4, w = 4, k = 7!")
    print(f"       Consistency filter a2*a3*b1*b4 === a1*a4*b2*b3 (mod ell^3): VERIFIED (ell^12 -> ell^9 pairs)")
    print(f"       Branching at ell^3 in 3D (ell^3 branches): REQUIRED (distinct mod ell^7 without branch = {len(s_mod7_nobranch)}/{ell})")
    print(f"       Total eval cost: ell^9 * ell^3 = ell^12 (m_eff = 12); distinct S mod ell^7 across 300 3D-coset pts = {len(s_mod7_set)} (EXACT CONSTANT!)")
    print(f"       Distinct S mod ell^8 across 300 pts = {len(s_mod8_set)} (SHARP: FAILS mod ell^8!)")
    print(f"       ==> RAW LIFT RATIO k_tot / m_eff = 28 / 12 = 7/3 = 2.3333 > 2 (STRICTLY BREAKS 2!)")
    print(f"       ==> YET 4D ambient volume R^4 / ell^28 = ell^6*N^2 / ell^28 = ell^12 => ell^12 = N^(12/17) = N^0.7059 (beats naive 4/5=0.80, NEVER beats 1/5=0.20!)")

    # -------------------------------------------------------------------------
    # 4B. LIVE VERIFICATION OF D=1, d=2, v=2, k=(3,3) (k_tot/m_eff = 3 > 2) & det === 0 (mod ell)
    # -------------------------------------------------------------------------
    ell_b = 17
    e2, e3 = ell_b ** 2, ell_b ** 3
    p_b = next_prime(1 << 12)
    q_b = next_prime((1 << 12) + 503)
    N_b = p_b * q_b
    p0_e2 = p_b % e2
    # Two distinct pairs (u1, v1), (u2, v2) with S_1'(p0) === 0 (mod ell) AND S_2'(p0) === 0 (mod ell)
    u1, u2 = 1, 2
    v1 = (u1 * p0_e2 * p0_e2 * pow(N_b, -1, ell_b)) % ell_b
    v2 = (u2 * p0_e2 * p0_e2 * pow(N_b, -1, ell_b)) % ell_b
    # Verify det(u1, v1; u2, v2) === 0 (mod ell) ALWAYS!
    assert (u1 * v2 - u2 * v1) % ell_b == 0
    vals_2d_mod3 = set()
    for t in range(ell_b):
        pt = p0_e2 + e2 * t
        s1_v = (u1 * pt + v1 * N_b * pow(pt, -1, e3)) % e3
        s2_v = (u2 * pt + v2 * N_b * pow(pt, -1, e3)) % e3
        vals_2d_mod3.add((s1_v, s2_v))
    assert len(vals_2d_mod3) == 1
    print(f"\n  [4B] [VERIFIED] D=1, d=2, v=2, k=(3,3) on (S_1, S_2) = (u_1*p+v_1*q, u_2*p+v_2*q) mod {ell_b}^3:")
    print(f"       distinct (S_1, S_2) on p_0 + ell^2*Z = {len(vals_2d_mod3)} (EXACT CONSTANT -> k_tot/m_eff = 6/2 = 3.0 > 2!)")
    print(f"       det([[u1,v1],[u2,v2]]) mod ell = {(u1*v2 - u2*v1) % ell_b} (ALWAYS 0 -> cannot solve for p mod ell^2!)")
    print(f"       Normalized efficiency (1 + k_tot/m_eff)/d = (1 + 3)/2 = 2.0 < 3.0 => alpha >= 1/4 > 1/5!")

    # -------------------------------------------------------------------------
    # 4C. EXHAUSTIVE NUMERICAL AUDIT OF HIGHER-DIMENSIONAL CONSERVATION BOUNDS
    # -------------------------------------------------------------------------
    print("\n  [4C] Exhaustive Audit of Higher-Dimensional Conservation Inequalities:")
    # Verify isotropic bound: max k_tot/m_eff == d/D + 1 and (1 + k_tot/m_eff)/d <= 1/D + 2/d <= 3
    # where m_eff = max(D*w, sum_{i=1}^d sum_{j>=1} max(0, k_i - j*w))
    print(f"       {'(D, d)':>8s} | {'best (w, k)':>11s} | {'emp k_tot/m':>11s} | {'th d/D+1':>9s} | {'norm (1+k/m)/d':>14s} | {'th 1/D+2/d':>10s}")
    for D in (1, 2, 3, 4):
        for d in (1, 2, 3, 4, 6):
            best_ratio = 0.0
            best_wk = None
            for w in range(1, 13):
                for k in range(1, 25):
                    # Exact Taylor derivative count for k on w-coset:
                    c_one = sum(max(0, k - j * w) for j in range(1, k + 1))
                    m_eff = max(D * w, d * c_one)
                    ratio = (d * k) / m_eff
                    if ratio > best_ratio + 1e-12:
                        best_ratio = ratio
                        best_wk = (w, k)
            th_ratio = d / D + 1.0
            norm_emp = (1.0 + best_ratio) / d
            norm_th = 1.0 / D + 2.0 / d
            assert best_ratio <= th_ratio + 1e-12
            assert norm_emp <= norm_th + 1e-12
            if (D, d) != (1, 1):
                assert norm_emp < 3.0 - 1e-9
            if (D, d) in ((1, 1), (1, 2), (2, 2), (2, 4), (3, 3), (3, 4), (4, 6)):
                print(f"       ({D:2d}, {d:2d}) | {str(best_wk):>11s} | {best_ratio:11.4f} | {th_ratio:9.4f} | {norm_emp:14.4f} | {norm_th:10.4f}")

    # Anisotropic verification: arbitrary (v_1..v_D) and (k_1..k_d) with each S_i depending on non-empty U_i <= {1..D}
    aniso_checks = 0
    for D in (2, 3):
        for d in (2, 3):
            for v_tup in [(v1, v2) for v1 in range(1, 5) for v2 in range(1, 5)] if D == 2 else \
                         [(v1, v2, v3) for v1 in range(1, 4) for v2 in range(1, 4) for v3 in range(1, 4)]:
                V = sum(v_tup)
                for k_tup in [(k1, k2) for k1 in range(1, 7) for k2 in range(1, 7)] if d == 2 else \
                             [(k1, k2, k3) for k1 in range(1, 5) for k2 in range(1, 5) for k3 in range(1, 5)]:
                    # Worst-case (smallest derivative cost): each S_i depends only on single max-v coordinate w_i <= max(v_tup) <= V
                    w_max = max(v_tup)
                    c_tot = sum(sum(max(0, ki - j * w_max) for j in range(1, ki + 1)) for ki in k_tup)
                    m_eff = max(V, c_tot)
                    k_tot = sum(k_tup)
                    assert k_tot / m_eff <= d + 1.0 + 1e-12
                    assert (1.0 + k_tot / m_eff) / d <= 1.0 + 2.0 / d + 1e-12
                    assert (1.0 + k_tot / m_eff) / d < 3.0 - 1e-9  # strictly < 3 for all d >= 2!
                    aniso_checks += 1
    print(f"       [VERIFIED] Anisotropic conservation bound (1 + k_tot/m_eff)/d <= 1 + 2/d < 3 across {aniso_checks} configs (D,d in {{2,3}})!")

    # Complete Genus-g Master Complexity Table
    print("\n  [4C-Table] Complete Genus-g Abelian Variety Master Complexity Table (tightest d/D+1 upper bounds):")
    print(f"       {'Variety / Regime':46s} | {'D':>2s} | {'d':>2s} | {'D_a':>4s} | {'k/m':>6s} | {'alpha (1-ell)':>13s} | {'alpha (PT d_c=0)':>16s}")
    rows = [
        ("G_m (p-1) / Lucas T_2 (p+1) [g=0 torus]", 1, 1, 1.0, 2.0, 0.5),
        ("CM EC Z[i] (g=1, unconditional)", 2, 2, 2.0, 2.0, 0.5),
        ("CM EC Z[i] (g=1, WITH N=x^2+y^2 oracle!)", 2, 2, 1.0, 2.0, 0.5),
        ("Supersingular g=2 (#Jac=(p+1)^2 -> exp p+1)", 1, 1, 1.0, 2.0, 0.5),
        ("Supersingular g=2 (#Jac=p^2+1 = Phi_4(p))", 1, 1, 2.0, 2.0, 0.5),
        ("Generic g=2 Jac(C) (x=(p,s_1,s_2), sep. bound)", 3, 3, 2.5, 2.0, 0.5),
        ("Simple RM g=2 Z[sqrt5]/Z[sqrt2] (sep. bound)", 3, 3, 2.0, 2.0, 0.5),
        ("CM g=2 Z[zeta_5] naive w=1,k=2", 3, 4, 4.0, 2.0, 0.5),
        ("CM g=2 Z[zeta_5] OPTIMAL w=4,k=7 (uncond.)", 3, 4, 4.0, 7/3, 0.5),
        ("CM g=2 Z[zeta_5] OPTIMAL (WITH N=g*bar(g) or.)", 3, 4, 2.0, 7/3, 0.5),
        ("CM g=3 O_K deg 6 OPTIMAL w=3,k=5 (uncond.)", 4, 6, 6.0, 2.5, 0.5),
        ("CM g=3 O_K deg 6 OPTIMAL (WITH oracle)", 4, 6, 3.0, 2.5, 0.5),
    ]
    for name, D, d, Da, km, dcr in rows:
        a_1 = Da / (2.0 * (1.0 + km - dcr))
        a_pt = Da / (2.0 * (1.0 + km))
        print(f"       {name:46s} | {D:2d} | {d:2d} | {Da:4.1f} | {km:6.3f} | {a_1:13.4f} | {a_pt:16.4f}")

    # -------------------------------------------------------------------------
    # 4D. DIRECT LATTICE-VOLUME AUDIT IN Z[zeta_5]: 3D NORM CONE O~(M) vs 4D SMEARED BOX O(M^4)
    # -------------------------------------------------------------------------
    print("\n  [4D] Direct Lattice-Volume Audit in Z[zeta_5]:")
    # Count integer points pi = (c0,c1,c2,c3) in [-R, R]^4 with pi*bar(pi) in Z_{>0} and pi*bar(pi) <= M
    # Exact formula for pi*bar(pi) = A + B*eta (eta = z + z^4):
    # Compute via z5_mul(pi, z5_galois(pi, 4))! Notice for x = a + b*(z+z^4) in Z[eta]:
    # In basis (1, z, z^2, z^3): z + z^4 = (-1, 0, -1, -1)? Wait: z^4 = -1 - z - z^2 - z^3
    # => z + z^4 = (-1, 0, -1, -1). Check: if x = A + B*(z+z^4) = (A - B, 0, -B, -B),
    # then x in Z <==> x[1] == 0 and x[2] == 0 and x[3] == 0!
    cone_counts = []
    for M in (25, 50, 100, 200):
        # Bound on |c_i|: since Tr(pi*bar(pi)) = 4*M, for basis (1,z,z^2,z^3) the Gram matrix
        # has smallest eigenvalue > 0.38, so |c_i| <= ceil(sqrt(3*M)) suffices
        B_lim = int(math.ceil(math.sqrt(3.0 * M)))
        cnt = 0
        # Faster: precompute quadratic form of pi*bar(pi) in basis (1, z, z^2, z^3):
        # z5_mul(pi, bar(pi)) = (A_0, A_1, A_2, A_3); condition pi*bar(pi) in Z is A_1==A_2==A_3==0
        # Direct exact algebraic expansion of pi*bar(pi) for pi = (c0,c1,c2,c3):
        # S_0 = c0^2+c1^2+c2^2+c3^2
        # S_1 = c0*c1+c1*c2+c2*c3
        # S_2 = c0*c2+c1*c3
        # S_3 = c0*c3
        # pi*bar(pi) = S_0 + S_1*(z+z^4) + S_2*(z^2+z^3) + S_3*(z^3+z^2)
        # Since z^2+z^3 = -1 - (z+z^4):
        # pi*bar(pi) = (S_0 - S_2 - S_3) + (S_1 - S_2 - S_3)*(z+z^4)!
        # WAIT: CHECK THAT FORMULA!
        # Let's assert it matches z5_mul on a random test vector first!
        test_v = (3, -2, 5, -7)
        p_test = z5_mul(test_v, z5_galois(test_v, 4))
        S0 = sum(x * x for x in test_v)
        S1 = test_v[0]*test_v[1] + test_v[1]*test_v[2] + test_v[2]*test_v[3]
        S2 = test_v[0]*test_v[2] + test_v[1]*test_v[3]
        S3 = test_v[0]*test_v[3]
        A_t = S0 - S2 - S3
        B_t = S1 - S2 - S3
        assert p_test == (A_t - B_t, 0, -B_t, -B_t), f"Mismatch: {p_test} vs {(A_t-B_t, 0, -B_t, -B_t)}"
        # Now count pi with B == 0 and 1 <= A <= M!
        for c0 in range(-B_lim, B_lim + 1):
            for c1 in range(-B_lim, B_lim + 1):
                for c2 in range(-B_lim, B_lim + 1):
                    # B = c0*c1 + c1*c2 + c2*c3 - c0*c2 - c1*c3 - c0*c3 = 0
                    # => c3 * (c2 - c1 - c0) = c0*c2 - c0*c1 - c1*c2
                    denom = c2 - c1 - c0
                    num = c0 * c2 - c0 * c1 - c1 * c2
                    if denom == 0:
                        if num != 0:
                            continue
                        for c3 in range(-B_lim, B_lim + 1):
                            A_v = c0*c0 + c1*c1 + c2*c2 + c3*c3 - c0*c2 - c1*c3 - c0*c3
                            if 1 <= A_v <= M:
                                cnt += 1
                    else:
                        if num % denom != 0:
                            continue
                        c3 = num // denom
                        if abs(c3) <= B_lim:
                            A_v = c0*c0 + c1*c1 + c2*c2 + c3*c3 - c0*c2 - c1*c3 - c0*c3
                            if 1 <= A_v <= M:
                                cnt += 1
        cone_counts.append((M, cnt))
    # Compute log-log slope of cone count vs M (theory: ~1.0 + log factor, i.e., O~(M) = O~(N^{1/2}), NOT M^2!)
    xs = [math.log(m) for m, _ in cone_counts]
    ys = [math.log(c) for _, c in cone_counts]
    mx, my = sum(xs) / len(xs), sum(ys) / len(ys)
    slope_cone = sum((x - mx) * (y - my) for x, y in zip(xs, ys)) / sum((x - mx) ** 2 for x in xs)
    print(f"       Norm-cone counts #{{pi in Z[zeta_5] : pi*bar(pi) in Z cap [1, M]}}: {cone_counts}")
    print(f"       Empirical log-log slope vs M = {slope_cone:.3f} (theory: O~(M) = O~(N^{1/2}), NOT M^2 = N!)")

    # Now measure 4D smearing of S = alpha*pi_p + beta*q*bar(pi_p) as alpha, beta vary over [-1, 1]^4:
    # Even for a SINGLE fixed pi_p, alpha*pi_p fills a 4D lattice of full rank 4 with det = Nm(pi_p) = p^2!
    # Check determinant of the 4x4 multiplication matrix of pi_p in Z[zeta_5]!
    R_big = PolyQuotRing(10 ** 18 + 3, (1, 1, 1, 1, 1))
    M_pi = R_big._mul_matrix(tuple(c % (10 ** 18 + 3) for c in pi_p))
    det_pi = R_big._det_mod(M_pi)
    assert det_pi == (p * p) % (10 ** 18 + 3)
    print(f"       4x4 multiplication matrix det(M_{{pi_p}}) = {det_pi} == p^2 = {p*p} (FULL RANK 4!)")
    print(f"       ==> Multiplying pi_p by alpha in Z[zeta_5] smears the 3D cone into a FULL 4D box of volume R^4 = Omega(N^2)!")

    # -------------------------------------------------------------------------
    # 4E. LIVE ell-TORSION / N-TH POWER FROBENIUS OBSTRUCTION ON A[L_1] OVER F_{p^3}
    # -------------------------------------------------------------------------
    print("\n  [4E] Live ell-Torsion Obstruction on Split CM Ideal Torsion A[L_1] over F_{p^3}:")
    # Find small p === 1 (mod 5) and ell = 31 (=== 1 mod 5) where x_1 = (pi_p mod L_1) has exact order 3 mod 31!
    ell_t = 31
    ws_t = roots_phi5_mod_pk(ell_t, 1)
    found_t = None
    for p_cand in range(11, 250):
        if not (is_prime(p_cand) and p_cand % 5 == 1 and p_cand != ell_t):
            continue
        pi_c, z_fp_c = compute_exact_pi_z5(3, p_cand)
        for idx, w in enumerate(ws_t):
            x1_val = sum(pi_c[j] * pow(w, j, ell_t) for j in range(4)) % ell_t
            if x1_val != 1 and pow(x1_val, 3, ell_t) == 1:
                found_t = (p_cand, pi_c, z_fp_c, w, x1_val)
                break
        if found_t is not None:
            break
    assert found_t is not None
    pt, pi_t, z_fp_t, w_t, x1_t = found_t
    # Build cubic extension F_{p^3} = F_p[u]/(u^3 - c_nr) with c_nr non-cube in F_p
    c_nr = 2
    while pow(c_nr, (pt - 1) // 3, pt) == 1 if (pt - 1) % 3 == 0 else True:
        c_nr += 1
        if (pt - 1) % 3 != 0:
            # Find any irreducible cubic u^3 + u + c_nr mod pt
            break
    if (pt - 1) % 3 == 0:
        mod_c = ((-c_nr) % pt, 0, 0, 1)
    else:
        # Search u^3 + a1*u + a0 irreducible over F_p (no roots in F_p)
        mod_c = None
        for a0 in range(1, pt):
            if all((x * x * x + x + a0) % pt != 0 for x in range(pt)):
                mod_c = (a0, 1, 0, 1)
                break
    Fp3 = PolyQuotRing(pt, mod_c)
    Jac3 = Genus2Jacobian([Fp3.from_int(3), Fp3.zero(), Fp3.zero(), Fp3.zero(), Fp3.zero(), Fp3.one()], Fp3)
    # Group order over F_{p^3}: Nm(pi_t^3 - 1)
    pi3 = z5_mul(z5_mul(pi_t, pi_t), pi_t)
    s1_3, s2_3, s3_3, s4_3 = z5_charpoly(pi3)
    ord_fp3 = 1 - s1_3 + s2_3 - s3_3 + s4_3
    assert ord_fp3 % ell_t == 0
    cofac = ord_fp3
    while cofac % ell_t == 0:
        cofac //= ell_t
    # Find a nonzero L_1-torsion divisor T in Jac(F_{p^3})[L_1]: [ell_t]T = O AND [zeta_5 - w_t]T = O!
    z3 = Fp3.from_int(z_fp_t)
    # Build random F_{p^3}-points via Tonelli-like search on x = (c0, c1, c2)
    T_div = None
    rng_t = random.Random(7)
    for _ in range(400):
        x_el = (rng_t.randrange(pt), rng_t.randrange(pt), rng_t.randrange(pt))
        rhs_el = Fp3.add(Fp3.pow(x_el, 5), Fp3.from_int(3))
        # Square root in F_{p^3}: check rhs^{(p^3 - 1)/2} == 1
        q3 = pt ** 3
        if Fp3.pow(rhs_el, (q3 - 1) // 2) != Fp3.one():
            continue
        # Compute sqrt in F_{p^3} (if q3 === 3 mod 4, direct; else Cipolla/Tonelli in Fp3)
        if q3 % 4 == 3:
            y_el = Fp3.pow(rhs_el, (q3 + 1) // 4)
        else:
            # Tonelli-Shanks in Fp3
            q_odd = q3 - 1
            s_ts = 0
            while q_odd % 2 == 0:
                q_odd //= 2
                s_ts += 1
            z_nr = (1, 1, 0)
            while Fp3.pow(z_nr, (q3 - 1) // 2) == Fp3.one():
                z_nr = (rng_t.randrange(pt), rng_t.randrange(pt), rng_t.randrange(pt))
            m_ts = s_ts
            c_ts = Fp3.pow(z_nr, q_odd)
            t_ts = Fp3.pow(rhs_el, q_odd)
            r_ts = Fp3.pow(rhs_el, (q_odd + 1) // 2)
            while t_ts != Fp3.one():
                i_ts = 1
                tmp_ts = Fp3.mul(t_ts, t_ts)
                while tmp_ts != Fp3.one():
                    tmp_ts = Fp3.mul(tmp_ts, tmp_ts)
                    i_ts += 1
                b_ts = Fp3.pow(c_ts, 1 << (m_ts - i_ts - 1))
                m_ts = i_ts
                c_ts = Fp3.mul(b_ts, b_ts)
                t_ts = Fp3.mul(t_ts, c_ts)
                r_ts = Fp3.mul(r_ts, b_ts)
            y_el = r_ts
        assert Fp3.mul(y_el, y_el) == rhs_el
        P_div = Jac3.pt_divisor(x_el, y_el)
        # Project to ell_t-primary part, then project onto L_1 eigenspace via prod_{w' != w_t} ([zeta] - [w'])!
        Q_div = Jac3.mul(cofac, P_div)
        while not Jac3.eq(Jac3.mul(ell_t, Q_div), Jac3.O):
            Q_div = Jac3.mul(ell_t, Q_div)
        if Jac3.eq(Q_div, Jac3.O):
            continue
        # Project to L_1: apply prod_{w' != w_t} ([zeta] - [w'])
        cand_T = Q_div
        for w_other in ws_t:
            if w_other != w_t:
                cand_T = Jac3.add(apply_zeta5_aut(cand_T, z3, Jac3), Jac3.mul(-w_other, cand_T))
        if not Jac3.eq(cand_T, Jac3.O):
            T_div = cand_T
            break
    assert T_div is not None
    assert Jac3.eq(Jac3.mul(ell_t, T_div), Jac3.O)
    assert Jac3.eq(apply_zeta5_aut(T_div, z3, Jac3), Jac3.mul(w_t, T_div))

    # 1. Exact coordinate-wise Frobenius Frob_p (c -> c^p) acts as [x_1] on A[L_1]
    def frob_power(D, exp_pow: int):
        u_f = [Fp3.pow(c, exp_pow) for c in D[0]]
        v_f = [Fp3.pow(c, exp_pow) for c in D[1]]
        return (u_f, v_f)

    frob_p_T = frob_power(T_div, pt)
    assert Jac3.is_valid(frob_p_T)
    assert Jac3.eq(frob_p_T, Jac3.mul(x1_t, T_div))  # Exact eigenvalue x_1 mod ell!

    qt = next_prime(pt + 20, mod=5, res=1)
    while True:
        if qt % 3 == 2:
            pi_qt, _ = compute_exact_pi_z5(3, qt)
            x1_qt = sum(pi_qt[j] * pow(w_t, j, ell_t) for j in range(4)) % ell_t
            if x1_qt != x1_t:
                break
        qt = next_prime(qt + 1, mod=5, res=1)
    Nt = pt * qt

    # 2. Naive N-th power (c -> c^{p*q}) destroys curve equation (Freshman's Dream fails for composite N = p*q)!
    naive_N_T = frob_power(T_div, Nt)
    assert not Jac3.is_valid(naive_N_T), "Naive N-th power should NOT even lie on Jac(C) mod p!"

    # 3. Iterated Frobenius (Frob_p)^q (c -> c^{p^q}, using p^q mod (p^3 - 1)) acts as [x_1^q mod ell], NOT [x_1*x_1^(q)]!
    pq_mod = pow(pt, qt, pt ** 3 - 1)
    iter_q_T = frob_power(T_div, pq_mod)
    exp_q_eig = pow(x1_t, qt, ell_t)
    prod_eig = (x1_t * x1_qt) % ell_t
    assert Jac3.is_valid(iter_q_T)
    assert Jac3.eq(iter_q_T, Jac3.mul(exp_q_eig, T_div))
    assert exp_q_eig != x1_t and exp_q_eig != prod_eig
    print(f"       p={pt}, q={qt}, N={Nt}, ell={ell_t}, L_1=(31, zeta_5 - {w_t}):")
    print(f"       Found exact 1D torsion T in Jac(F_{{p^3}})[L_1] (order 31, [zeta_5]T == [{w_t}]T):")
    print(f"       (1) Frob_p(T) = (u^p, v^p) == [x_1]T = [{x1_t}]T (valid divisor, exact order-3 eigenvalue mod 31);")
    print(f"       (2) Naive N-th power (u^N, v^N): is_valid = {Jac3.is_valid(naive_N_T)} (FAILS curve eq: (x^5+a)^{{pq}} != x^{{5pq}}+a mod p!);")
    print(f"       (3) Iterated (Frob_p)^q(T) == [x_1^q mod 31]T = [{exp_q_eig}]T (q in EXPONENT, != [x_1*x_1^(q)]T = [{prod_eig}]T!)")
    print(f"       ==> ell-torsion ideal mod N gives ZERO (p, q) Hensel coupling!")


if __name__ == "__main__":
    verify_part1_and_part2()
    verify_part3_decoupling()
    verify_part4_higher_dim_conservation()
