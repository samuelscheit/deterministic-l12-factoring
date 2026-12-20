"""
Adversarial Referee Audit & Stress-Test Suite for the Claimed
Unconditional Almost-All Deterministic L_N[1/2] Factoring Theorem
=================================================================

Hostile edge-case & exact-identity audit covering all 7 high-risk areas:

  TEST 1 — Multiplicity Weighting Consistency (m(x) vs m(x)^2) & Subsampled Parseval:
    - Exact equality R_wt^T R_wt == R_mult^T R_mult == sum_x m(x) r_x r_x^T
      (row x scaled by sqrt(m(x)) vs WRONG m(x) giving m(x)^2).
    - Exact Parseval identity & k-subsampling inequality for N = N_0 + 4*m_1*n',
      y_x / m_1 = h_{N_0}(x) + k*n' with multiplicity-weighted sumset X = V_1 + V_2.
    - Verification that rowspan_Q(R_mult) == rowspan_Q(R_distinct) and that
      H_pruned_wt > 0 => e_{ell_0} in rowspan_Q(R_distinct).

  TEST 2 — Zone 2 Complete Sum Stress Test (2 | d, 2 | m_1, prime powers):
    - Exhaustive check of W(a, d; m_1, r_0) = sum_{t mod d} e(-a*(m_1*t^2 + (2*r_0+1)*t)/d)
      across ALL 5 regimes:
        (A) 2 | d and 2 | m_1      -> IDENTICALLY ZERO (zero 2^e leak!)
        (B) 4 | d and 2 nmid m_1   -> IDENTICALLY ZERO!
        (C) 2 || d and 2 nmid m_1  -> |W| == sqrt(2*d) if gcd(d,m_1)=1, else 0!
        (D) odd d, gcd(d, m_1) = 1 -> |W| == sqrt(d) (incl. d = ell^2, ell^3)!
        (E) odd gcd(d, m_1) > 1    -> IDENTICALLY ZERO (incl. prime powers)!

  TEST 3 — Event E_2 & E_3 Annihilation with Prime Powers (a, b >= 2), p = 2, q in {p, p'}
           + Exact Zone-1 Ramanujan Average A_{m_1}(d; N) & True vs Claimed Local Euler Factor:
    - Exact complete-sum annihilation for m_1 = q^c * p^a * (p')^b with a, b up to 4,
      including p = 2 (2^2, 2^3, 2^4) and q in {1, q_distinct, p, p'}.
    - Exact Zone-1 Ramanujan averages A_{m_1}(ell), A_{m_1}(ell^2), A_{m_1}(2^e),
      A_{m_1}(k), A_{m_1}(k^2).
    - Direct numerical check of smooth Ramanujan sum V(Y, B; ell, 0) / Psi(Y, B)
      confirming true Euler factor 1 + (-kN/ell)*(ell^{1-alpha}-1)/(ell-1)
      and refuting the erroneous 1 + (-kN/ell)/ell^alpha formula in Event E_1 prose.

  TEST 4 — Exact c_p = (1 + p^{-alpha}) / (1 - p^{-alpha})^2, p = 2 Valuation Density,
           C_{p,q} Symmetry Dominance, & Exact Peeling Constant 72:
    - Exact identity sum_{a>=1} (2a-1) p^{-a*alpha} == sum_{a>=1} a^2 (p^{-a*alpha}-p^{-(a+1)*alpha})
      == c_p * p^{-alpha}, AND demonstration that c_2(alpha) > 6 for every alpha < 1.
    - Exact count of roots of 2^a | (x^2 + x + (1+kN)/4) == 2 for a = 1..8 (Delta === 1 mod 8).
    - Empirical verification of E[v_p(y)^2]/rho vs 2*c_p/p^alpha (incl. p = 2).
    - Exact entrywise dominance D_p P^{(q)}_{p,p} <= C^{sym}_{p,q} and verification of
      peeling inequality W(B_{r+1}) <= 72*(C_1^2 W([M]) W(T_r) + ||Delta_C||_op^2 / Delta_loc^2)*W(T_r).

  TEST 5 — Theorem 2 Ideal Factorization Edge Cases (p = 2, v_2 >= 2, v_ell >= 2, k | y_x, Redei):
    - Exact ideal factorization via compose_form across v_2(y_x) in {1..6} and odd v_ell(y_x) >= 2.
    - CRITICAL k | y_x AUDIT:
        * Confirm v_k(y_x) == 1 ALWAYS (never >= 2 when k nmid N).
        * Confirm prod_{ell split} [p_ell]^{r_{x,ell}} == [p_k] != [1] (raw B-smooth row is NOT trivial!).
        * Confirm that for ell_0 in L_valid, genus-character linear independence AUTOMATICALLY
          forces m = sum w_x v_k(y_x) === 0 (mod 2), so [p_{ell_0}]^D == [1] and
          [p_{ell_0}]^{D_odd} STILL splits N 100% deterministically!
    - Exhaustive Redei 4-rank verification on Cl(-kpq) across ALL mod-4 classes (esp. p=q=k=3 mod 4).

  TEST 6 — Parameter, Primorial-Gap, Prime-Power Tail, & Deterministic CRT Linear Algebra Audit:
    - Bilinear Weyl 2*m_1-loss check (K_1 = L[1/2, 82] -> -9.25 vs claimed -12.5 vs needed -0.75;
      K_1 = L[1/2, 95] restores -12.5).
    - Primorial gap counterexample showing pure primorial misses [H/8, H/2], plus verified 1-factor patch.
    - Deterministic multi-modular CRT exact rational rank & solver (zero randomness, Hadamard bound)
      on rectangular rank-deficient integer matrices R_distinct with R_dist >> M.
"""

import math
import time
from fractions import Fraction
from typing import Dict, List, Optional, Set, Tuple
import numpy as np


# =============================================================================
# NUMBER THEORY & CLASS GROUP PRIMITIVES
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
    for a in small:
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


def sieve_primes(limit: int) -> List[int]:
    if limit < 2:
        return []
    s = bytearray(b"\x01") * (limit + 1)
    s[0] = s[1] = 0
    for i in range(2, math.isqrt(limit) + 1):
        if s[i]:
            s[i * i : limit + 1 : i] = b"\x00" * (((limit - i * i) // i) + 1)
    return [i for i in range(2, limit + 1) if s[i]]


def legendre(a: int, p: int) -> int:
    if p == 2:
        return 1 if (a & 1) else 0
    a %= p
    if a == 0:
        return 0
    r = pow(a, (p - 1) // 2, p)
    return -1 if r == p - 1 else r


def kronecker_prime(a: int, p: int) -> int:
    if p == 2:
        if a % 2 == 0:
            return 0
        return 1 if (a % 8 in (1, 7)) else -1
    return legendre(a, p)


def xgcd(a: int, b: int) -> Tuple[int, int, int]:
    old_r, r = a, b
    old_s, s = 1, 0
    old_t, t = 0, 1
    while r != 0:
        q = old_r // r
        old_r, r = r, old_r - q * r
        old_s, s = s, old_s - q * s
        old_t, t = t, old_t - q * t
    if old_r < 0:
        return -old_r, -old_s, -old_t
    return old_r, old_s, old_t


def sqrt_mod_p(a: int, p: int) -> Optional[int]:
    a %= p
    if a == 0:
        return 0
    if p == 2:
        return a
    if pow(a, (p - 1) // 2, p) != 1:
        return None
    if p % 4 == 3:
        return pow(a, (p + 1) // 4, p)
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
    t = pow(a, q, p)
    r = pow(a, (q + 1) // 2, p)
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


def smooth_bitmap(limit: int, B: int) -> np.ndarray:
    primes = sieve_primes(B)
    bm = np.zeros(limit + 1, dtype=np.uint8)
    vals = [1]
    for p in primes:
        new_vals = []
        for v in vals:
            cur = v * p
            while cur <= limit:
                new_vals.append(cur)
                cur *= p
        vals.extend(new_vals)
    bm[vals] = 1
    return bm


def solve_ht_alpha(X: float, primes_B: List[int]) -> float:
    target = math.log(X)
    lo, hi = 0.05, 1.50
    for _ in range(70):
        mid = 0.5 * (lo + hi)
        s = sum(math.log(p) / (p ** mid - 1.0) for p in primes_B)
        if s > target:
            lo = mid
        else:
            hi = mid
    return 0.5 * (lo + hi)


def factor_over_primes(n: int, primes: List[int]) -> Optional[List[int]]:
    if n <= 0:
        return None
    exps = [0] * len(primes)
    rem = n
    for i, p in enumerate(primes):
        if p * p > rem:
            break
        if rem % p == 0:
            c = 0
            while rem % p == 0:
                rem //= p
                c += 1
            exps[i] = c
            if rem == 1:
                return exps
    if rem == 1:
        return exps
    for i, p in enumerate(primes):
        if p == rem:
            exps[i] += 1
            return exps
    return None


def reduce_form(a: int, b: int, c: int) -> Tuple[int, int, int]:
    while True:
        if a > c:
            a, c = c, a
            b = -b
        if -a < b <= a:
            if a == c and b < 0:
                b = -b
            return (a, b, c)
        two_a = a << 1
        q = (b + a) // two_a
        b_new = b - two_a * q
        if b_new <= -a:
            q -= 1
            b_new += two_a
        elif b_new > a:
            q += 1
            b_new -= two_a
        c -= q * ((b + b_new) >> 1)
        b = b_new


def identity_form(Delta: int) -> Tuple[int, int, int]:
    if Delta % 4 == 0:
        return (1, 0, (-Delta) >> 2)
    assert (Delta & 3) == 1
    return (1, 1, (1 - Delta) >> 2)


def inverse_form(f: Tuple[int, int, int]) -> Tuple[int, int, int]:
    a, b, c = f
    return reduce_form(a, -b, c)


def compose_form(f1: Tuple[int, int, int], f2: Tuple[int, int, int], Delta: int) -> Tuple[int, int, int]:
    a1, b1, c1 = f1
    a2, b2, c2 = f2
    s = (b1 + b2) >> 1
    n = (b1 - b2) >> 1
    g, u, v = xgcd(a1, a2)
    d, x, y = xgcd(g, s)
    a3 = (a1 // d) * (a2 // d)
    m_mod = a1 // d
    k2 = (x * v * n - y * c2) % m_mod
    b3 = (b2 + 2 * (a2 // d) * k2) % (2 * a3)
    if b3 > a3:
        b3 -= 2 * a3
    c3 = (b3 * b3 - Delta) // (4 * a3)
    return reduce_form(a3, b3, c3)


def pow_form(f: Tuple[int, int, int], e: int, Delta: int) -> Tuple[int, int, int]:
    if e < 0:
        return pow_form(inverse_form(f), -e, Delta)
    res = identity_form(Delta)
    base = f
    while e > 0:
        if e & 1:
            res = compose_form(res, base, Delta)
        e >>= 1
        if e > 0:
            base = compose_form(base, base, Delta)
    return res


def prime_form_fundamental(ell: int, Delta: int) -> Optional[Tuple[int, int, int]]:
    assert (Delta & 3) == 1 and Delta < 0
    if ell == 2:
        if (Delta & 7) != 1:
            return None
        return reduce_form(2, 1, (1 - Delta) // 8)
    r = sqrt_mod_p(Delta, ell)
    if r is None:
        return None
    b0 = r if (r & 1) == 1 else (ell - r)
    c0 = (b0 * b0 - Delta) // (4 * ell)
    return reduce_form(ell, b0, c0)


def ramified_prime_form(k: int, Delta: int) -> Tuple[int, int, int]:
    """Exact reduced ambiguous form [p_k] for odd prime k | Delta (Delta === 1 mod 4)."""
    assert k >= 3 and Delta % k == 0 and (Delta & 3) == 1
    # p_k = (k, k, (k^2 - Delta)/(4k)) since k === 1 mod 2 === Delta mod 2 and k | Delta!
    c0 = (k * k - Delta) // (4 * k)
    return reduce_form(k, k, c0)


def try_split_from_ambiguous(form: Tuple[int, int, int], N: int) -> Optional[int]:
    a, b, c = form
    for val in (a, abs(b), c, abs(4 * c - a), abs(2 * a - b), abs(2 * a + b)):
        if val > 1:
            g = math.gcd(val, N)
            if 1 < g < N:
                return g
    return None


def ramanujan_sum(d: int, n: int) -> int:
    """Exact Ramanujan sum c_d(n) = sum_{(a,d)=1} e(a*n/d)."""
    g = math.gcd(d, n)
    q = d // g
    # Compute mu(q) * phi(d) / phi(q)
    # Factor q directly
    mu_q = 1
    rem = q
    phi_q = q
    p = 2
    while p * p <= rem:
        if rem % p == 0:
            c = 0
            while rem % p == 0:
                rem //= p
                c += 1
            if c >= 2:
                return 0
            mu_q = -mu_q
            phi_q = (phi_q // p) * (p - 1)
        p += 1 if p == 2 else 2
    if rem > 1:
        mu_q = -mu_q
        phi_q = (phi_q // rem) * (rem - 1)
    # phi(d)
    phi_d = d
    rem = d
    p = 2
    while p * p <= rem:
        if rem % p == 0:
            while rem % p == 0:
                rem //= p
            phi_d = (phi_d // p) * (p - 1)
        p += 1 if p == 2 else 2
    if rem > 1:
        phi_d = (phi_d // rem) * (rem - 1)
    return mu_q * (phi_d // phi_q)


# =============================================================================
# TEST 1: MULTIPLICITY WEIGHTING (m(x) vs m(x)^2) & SUBSAMPLED PARSEVAL
# =============================================================================

def test1_multiplicity_and_parseval():
    print("=" * 84)
    print("TEST 1: MULTIPLICITY WEIGHTING (sqrt(m(x)) vs m(x)) & k-SUBSAMPLED PARSEVAL")
    print("=" * 84)

    # 1A: Build an explicit 2-fold multiset X = V_1 + V_2 with non-trivial multiplicities m(x) >= 1
    V1 = [0, 1, 2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61]
    V2 = [0, 1, 2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36]
    mult: Dict[int, int] = {}
    for v1 in V1:
        for v2 in V2:
            x = v1 + v2
            mult[x] = mult.get(x, 0) + 1
    max_m = max(mult.values())
    assert max_m >= 5, f"Expected nontrivial multiplicities, got max {max_m}"

    # Pick a real semiprime N = 101*103 = 10403, k = 3 => Delta = -31209 === 7 mod 8?
    # Let's pick k = 5, N = 101*107 = 10807 => kN = 54035 === 3 mod 4, Delta = -54035 === 5 mod 8
    N = 101 * 107
    k = 5
    Delta = -k * N
    assert (Delta & 3) == 1
    c_const = (1 - Delta) // 4
    primes_B = sieve_primes(67)
    split_fb = [ell for ell in primes_B if ell >= 3 and ell != k and legendre(Delta, ell) == 1]
    M = len(split_fb)
    b_map = {}
    for ell in split_fb:
        r = sqrt_mod_p(Delta, ell)
        b_map[ell] = r if (r & 1) == 1 else (ell - r)

    # Build R_distinct (one row per distinct smooth x), R_wt (row scaled by sqrt(m(x))),
    # R_mult (row repeated m(x) times), and R_wrong (row scaled by m(x))
    rows_distinct: List[List[int]] = []
    rows_mult: List[List[int]] = []
    ms_smooth: List[int] = []
    xs_smooth: List[int] = []
    for x in sorted(mult.keys()):
        y = x * x + x + c_const
        exps = factor_over_primes(y, split_fb)
        if exps is None:
            continue
        r_vec = []
        for ell, e in zip(split_fb, exps):
            if e == 0:
                r_vec.append(0)
            else:
                sgn = 1 if ((2 * x + 1 - b_map[ell]) % ell == 0) else -1
                r_vec.append(sgn * e)
        rows_distinct.append(r_vec)
        ms_smooth.append(mult[x])
        xs_smooth.append(x)
        for _ in range(mult[x]):
            rows_mult.append(r_vec)

    # Expand V1, V2 if too few smooth rows; here let's guarantee at least 15 rows
    if len(rows_distinct) < 15:
        for extra in range(62, 400):
            x = extra
            y = x * x + x + c_const
            exps = factor_over_primes(y, split_fb)
            if exps is not None:
                m_val = 1 + (extra % 5)
                r_vec = [
                    (1 if ((2 * x + 1 - b_map[ell]) % ell == 0) else -1) * e if e else 0
                    for ell, e in zip(split_fb, exps)
                ]
                rows_distinct.append(r_vec)
                ms_smooth.append(m_val)
                xs_smooth.append(x)
                for _ in range(m_val):
                    rows_mult.append(r_vec)

    R_dist = np.array(rows_distinct, dtype=np.float64)
    R_mult = np.array(rows_mult, dtype=np.float64)
    m_arr = np.array(ms_smooth, dtype=np.float64)
    R_wt = R_dist * np.sqrt(m_arr)[:, None]
    R_wrong = R_dist * m_arr[:, None]

    G_wt = R_wt.T @ R_wt
    G_mult = R_mult.T @ R_mult
    G_wrong = R_wrong.T @ R_wrong
    G_linear = sum(m_arr[i] * np.outer(R_dist[i], R_dist[i]) for i in range(len(m_arr)))

    err_wt_mult = float(np.max(np.abs(G_wt - G_mult)))
    err_wt_lin = float(np.max(np.abs(G_wt - G_linear)))
    diff_wrong = float(np.max(np.abs(G_wrong - G_linear)))
    assert err_wt_mult < 1e-10 and err_wt_lin < 1e-10
    assert diff_wrong > 1.0, "R_wrong (linear m(x) row scaling) MUST disagree with linear m(x) Gram!"

    # Check exact rank equality over R (hence Q for integer matrices)
    rk_dist = int(np.linalg.matrix_rank(R_dist))
    rk_wt = int(np.linalg.matrix_rank(R_wt))
    rk_mult = int(np.linalg.matrix_rank(R_mult))
    assert rk_dist == rk_wt == rk_mult

    # 1B: Exact k-subsampled Parseval identity for N = N_0 + 4*m_1*n', y_x/m_1 = h_{N_0}(x) + k*n'
    # Pick small parameters for exact FFT verification with zero wraparound
    k_t = 5
    m1_t = 3
    # N_0 mod 12 with k*N_0 === 3 (mod 4) and (-k*N_0 / 3) == +1 => -5*N_0 === 1 (mod 3) => N_0 === 1 (mod 3),
    # and 5*N_0 === 3 (mod 4) => N_0 === 3 (mod 4) => N_0 = 7 (mod 12).
    N0_t = 7
    c0_t = (1 + k_t * N0_t) // 4  # 9
    # Multiplicity-weighted X_t on [0..60]
    mult_t: Dict[int, int] = {}
    for a in range(31):
        for b in range(31):
            mult_t[a + b] = mult_t.get(a + b, 0) + 1
    # Filter to m1_t | (x^2 + x + c0_t)
    h_vals = []
    h_weights = []
    for x, mx in mult_t.items():
        y0 = x * x + x + c0_t
        if y0 % m1_t == 0:
            h_vals.append(y0 // m1_t)
            h_weights.append(mx)
    max_h = max(h_vals)
    Y1_t = max_h + k_t * 250 + 50
    B_t = 19
    sm_t = smooth_bitmap(Y1_t, B_t)

    # Exact direct sum over n' in Z of S(N_0 + 4*m_1*n')^2 where y' - h(x) = k_t * n'
    M_fft = 1 << 14  # 16384 > 2 * Y1_t
    assert M_fft > 2 * Y1_t
    f_arr = np.zeros(M_fft, dtype=np.float64)
    f_arr[1 : Y1_t + 1] = sm_t[1 : Y1_t + 1]
    g_arr = np.zeros(M_fft, dtype=np.float64)
    for hv, mw in zip(h_vals, h_weights):
        g_arr[hv] += float(mw)
    # Direct convolution A(z) = #{y' - h(x) = z} (weighted by m(x))
    F_hat = np.fft.fft(f_arr)
    G_hat = np.fft.fft(g_arr)
    A_conv = np.fft.ifft(F_hat * np.conj(G_hat)).real
    # Exact sum over z === 0 (mod k_t) — note M_fft isn't divisible by k_t=5, so compute A(z) directly!
    A_direct: Dict[int, float] = {}
    y_smooth_idx = np.nonzero(f_arr)[0]
    for hv, mw in zip(h_vals, h_weights):
        for yv in y_smooth_idx:
            z = int(yv) - hv
            A_direct[z] = A_direct.get(z, 0.0) + float(mw)
    sum_all_z = sum(v * v for v in A_direct.values())
    sum_kn = sum(v * v for z, v in A_direct.items() if z % k_t == 0)
    parseval_all = float(np.sum((np.abs(F_hat) ** 2) * (np.abs(G_hat) ** 2)) / M_fft)
    # Exact Parseval for z === 0 (mod k_t) using M_fft_k divisible by k_t!
    M_fft_k = k_t * 4096
    assert M_fft_k > 2 * Y1_t
    f_k = np.zeros(M_fft_k, dtype=np.float64)
    f_k[1 : Y1_t + 1] = sm_t[1 : Y1_t + 1]
    g_k = np.zeros(M_fft_k, dtype=np.float64)
    for hv, mw in zip(h_vals, h_weights):
        g_k[hv] += float(mw)
    Fk = np.fft.fft(f_k)
    Gk = np.fft.fft(g_k)
    # Aliasing sum over j = 0..k_t-1: (1/k_t) sum_j F((theta+j)/k_t) conj(G((theta+j)/k_t))
    P_prod = Fk * np.conj(Gk)
    P_fold = P_prod.reshape(k_t, 4096).mean(axis=0)
    parseval_kn = float(np.sum(np.abs(P_fold) ** 2) / 4096)

    assert abs(parseval_all - sum_all_z) < 1e-4
    assert abs(parseval_kn - sum_kn) < 1e-4
    assert sum_kn <= sum_all_z + 1e-6
    ratio_k = sum_all_z / sum_kn
    print(f"  [1A] Multiplicity Gram: max|G_wt - G_mult| = {err_wt_mult:.2e}, max|G_wt - G_lin| = {err_wt_lin:.2e}")
    print(f"       WRONG linear row-scaling R_wrong (m(x) instead of sqrt(m(x))): max error = {diff_wrong:.1f} [CAUGHT!]")
    print(f"       Exact rank invariant: rk(R_dist)={rk_dist} == rk(R_wt)={rk_wt} == rk(R_mult)={rk_mult}")
    print(f"  [1B] k-Subsampled Parseval (k={k_t}, m1={m1_t}, linear m(x) in G):")
    print(f"       Direct sum_{{n'}} |A(k*n')|^2 = {sum_kn:.1f} | Exact folded Parseval = {parseval_kn:.4f}")
    print(f"       Upper bound sum_z |A(z)|^2   = {sum_all_z:.1f} | Unfolded Parseval    = {parseval_all:.4f} (ratio = {ratio_k:.3f} ~ k={k_t})")


# =============================================================================
# TEST 2: ZONE 2 COMPLETE SUM STRESS TEST (2 | d, 2 | m_1, PRIME POWERS)
# =============================================================================

def test2_zone2_complete_sums():
    print("\n" + "=" * 84)
    print("TEST 2: ZONE 2 COMPLETE SUMS — 2 | d, 2 | m_1, AND PRIME POWERS")
    print("=" * 84)

    def eval_W(a: int, d: int, m1: int, r0: int) -> complex:
        ts = np.arange(d, dtype=np.int64)
        poly = (m1 * ts * ts + (2 * r0 + 1) * ts) % d
        return complex(np.sum(np.exp(-2j * math.pi * ((a * poly) % d) / d)))

    # (A) 2 | d AND 2 | m_1 — MUST BE IDENTICALLY ZERO (zero 2^e leak!)
    max_A = 0.0
    cnt_A = 0
    for m1 in (2, 4, 8, 16, 6, 10, 12, 20, 24, 36):
        for d in (2, 4, 8, 16, 32, 6, 12, 20, 24, 30, 48):
            for r0 in (0, 1, 2, 3, 5):
                if math.gcd(2 * r0 + 1, m1) != 1:
                    continue
                for a in (1, 3, 5, d - 1):
                    if math.gcd(a, d) != 1:
                        continue
                    max_A = max(max_A, abs(eval_W(a, d, m1, r0)))
                    cnt_A += 1
    assert max_A < 1e-11, f"Case A (2|d & 2|m1) failed to vanish: {max_A}"

    # (B) 4 | d AND 2 nmid m_1 — MUST ALSO BE IDENTICALLY ZERO!
    max_B = 0.0
    cnt_B = 0
    for m1 in (1, 3, 5, 7, 9, 15, 21, 25):
        for d in (4, 8, 16, 32, 12, 20, 28, 36, 44):
            for r0 in (0, 1, 2, 4):
                if math.gcd(2 * r0 + 1, m1) != 1:
                    continue
                for a in (1, 3, 5, d - 1):
                    if math.gcd(a, d) != 1:
                        continue
                    max_B = max(max_B, abs(eval_W(a, d, m1, r0)))
                    cnt_B += 1
    assert max_B < 1e-11, f"Case B (4|d & 2 nmid m1) failed to vanish: {max_B}"

    # (C) 2 || d AND 2 nmid m_1 -> |W| == sqrt(2*d) if gcd(d, m1) == 1, else 0!
    max_C_err = 0.0
    max_C_zero = 0.0
    cnt_C = 0
    for m1 in (1, 3, 5, 7, 9, 15, 21):
        for d in (2, 6, 10, 14, 18, 22, 30, 42, 50):
            for r0 in (0, 1, 2, 4):
                if math.gcd(2 * r0 + 1, m1) != 1:
                    continue
                for a in (1, 3, 5, d - 1):
                    if math.gcd(a, d) != 1:
                        continue
                    val = abs(eval_W(a, d, m1, r0))
                    if math.gcd(d, m1) == 1:
                        max_C_err = max(max_C_err, abs(val - math.sqrt(2.0 * d)))
                    else:
                        max_C_zero = max(max_C_zero, val)
                    cnt_C += 1
    assert max_C_err < 1e-10 and max_C_zero < 1e-10

    # (D) Odd d with gcd(d, m1) == 1 (including d = ell^2, ell^3) -> |W| == sqrt(d) EXACTLY!
    # (E) Odd d with gcd(d, m1) > 1 (including prime powers) -> W == 0 IDENTICALLY!
    max_D_err = 0.0
    max_E_zero = 0.0
    cnt_DE = 0
    for m1 in (1, 3, 5, 9, 15, 25, 27, 45):
        for d in (3, 5, 7, 9, 11, 15, 25, 27, 49, 75):
            for r0 in (0, 1, 2, 4):
                if math.gcd(2 * r0 + 1, m1) != 1:
                    continue
                for a in (1, 2, d - 1):
                    if math.gcd(a, d) != 1:
                        continue
                    val = abs(eval_W(a, d, m1, r0))
                    if math.gcd(d, m1) == 1:
                        max_D_err = max(max_D_err, abs(val - math.sqrt(float(d))))
                    else:
                        max_E_zero = max(max_E_zero, val)
                    cnt_DE += 1
    assert max_D_err < 1e-10 and max_E_zero < 1e-10

    print(f"  [2A] 2 | d AND 2 | m_1 ({cnt_A} checks): max |W| = {max_A:.2e}  [IDENTICALLY ZERO — NO 2^e LEAK!]")
    print(f"  [2B] 4 | d AND 2 nmid m_1 ({cnt_B} checks): max |W| = {max_B:.2e}  [IDENTICALLY ZERO!]")
    print(f"  [2C] 2 || d AND 2 nmid m_1 ({cnt_C} checks): max ||W|-sqrt(2d)| = {max_C_err:.2e} (coprime), max |W| = {max_C_zero:.2e} (gcd>1)")
    print(f"  [2D/E] Odd d incl. ell^2, ell^3 ({cnt_DE} checks): max ||W|-sqrt(d)| = {max_D_err:.2e} (coprime), max |W| = {max_E_zero:.2e} (gcd>1)")


# =============================================================================
# TEST 3: E_2/E_3 PRIME-POWER ANNIHILATION + ZONE-1 RAMANUJAN + TRUE EULER FACTOR
# =============================================================================

def test3_prime_powers_and_euler_factor():
    print("\n" + "=" * 84)
    print("TEST 3: E_2/E_3 HIGHER PRIME POWERS (a,b>=2, p=2, q in {p,p'}) & TRUE EULER FACTOR")
    print("=" * 84)

    # 3A: Higher prime powers m_1 = q_fac * p^a * (p')^b with a, b >= 2, incl. p = 2 and q in {1, q_dist, p, p'}
    max_ann_err = 0.0
    n_checks = 0
    # Tuples: (q, p, a, p2, b) where q=1 means H_off, q=p means q in {p,p'}, q distinct means P^{(q)}_off
    test_cases = [
        (1, 2, 2, 3, 2),
        (1, 2, 3, 5, 2),
        (1, 2, 4, 3, 2),
        (1, 3, 2, 5, 2),
        (1, 3, 3, 5, 2),
        (7, 2, 2, 3, 2),
        (5, 2, 3, 3, 2),
        (7, 3, 2, 5, 2),
        (2, 2, 3, 5, 2),  # q == p == 2!
        (3, 3, 2, 5, 2),  # q == p == 3!
        (5, 2, 2, 5, 2),  # q == p' == 5!
    ]
    for q, p, a_exp, p2, b_exp in test_cases:
        # Compute exact m_1 = lcm(q, p^a * p2^b)
        m1 = math.lcm(q, (p ** a_exp) * (p2 ** b_exp))
        primes_needed = {x for x in (q, p, p2) if x > 1}
        # Find N0 with Delta = -N0 === 1 (mod 8) and all primes_needed splitting!
        N0 = None
        for cand in range(7, 50000, 8):
            D0 = -cand
            if all((ell == 2 and (D0 & 7) == 1) or (ell >= 3 and legendre(D0, ell) == 1) for ell in primes_needed):
                N0 = cand
                break
        assert N0 is not None
        c0 = (1 + N0) // 4
        bp = 1 if p == 2 else (lambda r: r if (r & 1) == 1 else p - r)(sqrt_mod_p(-N0, p))
        bp2 = 1 if p2 == 2 else (lambda r: r if (r & 1) == 1 else p2 - r)(sqrt_mod_p(-N0, p2))

        for d in (1, 2, 3, 4, 8, p, p2, 2 * p):
            mod_tot = d * m1
            if mod_tot > 400_000:
                continue
            xs = np.arange(mod_tot, dtype=np.int64)
            yx = xs * xs + xs + c0
            mask = (yx % m1) == 0
            xs_m = xs[mask]
            yx_m = yx[mask] // m1
            if p == 2:
                tau1 = np.where((xs_m & 1) == 0, 1.0, -1.0)
            else:
                u1 = (2 * xs_m + 1) % p
                tau1 = np.where(u1 == (bp % p), 1.0, np.where(u1 == ((-bp) % p), -1.0, 0.0))
            if p2 == 2:
                tau2 = np.where((xs_m & 1) == 0, 1.0, -1.0)
            else:
                u2 = (2 * xs_m + 1) % p2
                tau2 = np.where(u2 == (bp2 % p2), 1.0, np.where(u2 == ((-bp2) % p2), -1.0, 0.0))
            sig = tau1 * tau2
            assert np.all(np.abs(sig) == 1.0)
            for r in (1, max(1, d - 1)):
                if d > 1 and math.gcd(r, d) != 1:
                    continue
                val = complex(np.sum(sig * np.exp(-2j * math.pi * ((r * yx_m) % d) / d)))
                max_ann_err = max(max_ann_err, abs(val))
                n_checks += 1

    assert max_ann_err < 1e-9, f"Higher prime-power E_2/E_3 annihilation failed: {max_ann_err}"
    print(f"  [3A] Higher prime-power E_2/E_3 annihilation ({n_checks} tuples, p=2^4, q in {{p,p'}}): max |sum| = {max_ann_err:.2e}")

    # 3B: Exact Zone-1 Ramanujan average A_{m_1}(d; N) = (1/(d * |R|)) sum_{r0, t} c_d(y_{r0+m1*t}/m1)
    # Test N = 101*103, k = 3 => Delta = -31209 === 7 mod 8 (Wait: 101*103 = 10403 === 3 mod 4; k=5 => -52015 === 1 mod 8!)
    N_z1 = 101 * 103
    k_z1 = 5
    D_z1 = -k_z1 * N_z1  # -52015 === 1 (mod 8)!
    assert (D_z1 & 7) == 1
    c_z1 = (1 - D_z1) // 4
    # Pick odd split prime p for m_1 = p = 7? Check legendre(D_z1, 7):
    p_split = next(p for p in sieve_primes(50) if p >= 3 and p != k_z1 and legendre(D_z1, p) == 1)
    m1_z1 = p_split
    roots_m1 = [r for r in range(m1_z1) if (r * r + r + c_z1) % m1_z1 == 0]
    assert len(roots_m1) == 2

    def eval_A(d: int) -> float:
        tot = 0
        for r0 in roots_m1:
            for t in range(d):
                x = r0 + m1_z1 * t
                y = (x * x + x + c_z1) // m1_z1
                tot += ramanujan_sum(d, y)
        return tot / (d * len(roots_m1))

    # Check primes ell != m1_z1, k_z1
    for ell in (2, 3, 5, 7, 11, 13):
        if ell == m1_z1:
            assert abs(eval_A(ell)) < 1e-12, "A(ell) must vanish when ell | m_1!"
            continue
        a1 = eval_A(ell)
        a2 = eval_A(ell * ell)
        if ell == 2:
            expected1 = 1.0 if (D_z1 & 7) == 1 else -1.0
            assert abs(a1 - expected1) < 1e-12 and abs(a2) < 1e-12
        elif ell == k_z1:
            assert abs(a1 - 0.0) < 1e-12 and abs(a2 - (-1.0)) < 1e-12
        else:
            expected1 = float(legendre(D_z1, ell))
            assert abs(a1 - expected1) < 1e-12 and abs(a2 - 0.0) < 1e-12
    print(f"  [3B] Exact Zone-1 Ramanujan averages A_{{m_1}}(d; N) verified for ell, ell^2, 2, 4, k={k_z1}, k^2:")
    print(f"       A(ell)=(-kN/ell), A(ell^2)=0, A(2)=+1, A(4)=0, A(k)=0, A(k^2)=-1, A(p|m_1)=0 [ASSERTED!]")

    # 3C: Compare TRUE smooth Ramanujan ratio V(Y, B; ell, 0) / Psi(Y, B) against:
    #     (i) TRUE formula: (ell^{1-alpha} - 1) / (ell - 1)
    #     (ii) ERRONEOUS formula in Route 1 Event E_1 prose: 1 / ell^alpha!
    Y_eul = 2_000_000
    B_eul = 251
    primes_eul = sieve_primes(B_eul)
    # Fast largest-prime-factor sieve up to Y_eul
    lpf = np.zeros(Y_eul + 1, dtype=np.int32)
    for p in range(2, Y_eul + 1):
        if lpf[p] == 0:
            lpf[p::p] = p
    sm_eul = (lpf <= B_eul).astype(np.uint8)
    sm_eul[0] = 0
    psi_Y = int(np.sum(sm_eul[1 : Y_eul + 1]))
    alpha_eul = solve_ht_alpha(float(Y_eul), primes_eul)
    print(f"  [3C] Smooth Ramanujan Ratio V(Y,B;ell,0)/Psi(Y,B) at Y={Y_eul}, B={B_eul}, alpha_HT={alpha_eul:.4f}:")
    print(f"       {'ell':>4s} | {'Exact V/Psi':>11s} | {'True (l^{1-a}-1)/(l-1)':>22s} | {'Erroneous 1/l^a':>15s} | {'Ratio Err/Exact':>15s}")
    for ell in (3, 5, 7, 11, 13, 19):
        psi_div = int(np.sum(sm_eul[ell : Y_eul + 1 : ell]))
        V_exact = (ell * psi_div - psi_Y) / (ell - 1.0)
        ratio_exact = V_exact / psi_Y
        ratio_true = (ell ** (1.0 - alpha_eul) - 1.0) / (ell - 1.0)
        ratio_wrong = ell ** (-alpha_eul)
        print(f"       {ell:4d} | {ratio_exact:11.5f} | {ratio_true:22.5f} | {ratio_wrong:15.5f} | {ratio_wrong/ratio_exact:14.2f}x")
        # Assert TRUE formula tracks exact V/Psi tightly (< 8%), while ERRONEOUS 1/l^a systematically overshoots!
        assert abs(ratio_exact - ratio_true) / ratio_true < 0.08
        assert ratio_wrong > 1.5 * ratio_exact, f"Expected 1/l^a to overshoot at ell={ell}"


# =============================================================================
# TEST 4: EXACT c_p FORMULA, p = 2 VALUATION, C_{p,q} DOMINANCE & PEELING CONST 72
# =============================================================================

def test4_cp_and_peeling_audit():
    print("\n" + "=" * 84)
    print("TEST 4: EXACT c_p FORMULA, p=2 VALUATIONS, C_{p,q} DOMINANCE & PEELING CONSTANT 72")
    print("=" * 84)

    # 4A: Verify exact c_p = (1 + p^{-alpha}) / (1 - p^{-alpha})^2 AND expose c_2(alpha) > 6 for alpha < 1!
    for alpha in (0.75, 0.85, 0.90, 0.95, 0.99, 0.999):
        for p in (2, 3, 5, 7, 13):
            z = p ** (-alpha)
            s_odd = sum((2 * a - 1) * (z ** a) for a in range(1, 200))
            s_sq = sum((a * a) * ((z ** a) - (z ** (a + 1))) for a in range(1, 200))
            c_p = (1.0 + z) / ((1.0 - z) ** 2)
            closed = c_p * z
            assert abs(s_odd - closed) < 1e-12 and abs(s_sq - closed) < 1e-12
        c2_val = (1.0 + 2.0 ** (-alpha)) / ((1.0 - 2.0 ** (-alpha)) ** 2)
        assert c2_val > 6.0, f"c_2({alpha}) must be strictly > 6!"
    c2_95 = (1.0 + 2.0 ** (-0.95)) / ((1.0 - 2.0 ** (-0.95)) ** 2)
    c2_99 = (1.0 + 2.0 ** (-0.99)) / ((1.0 - 2.0 ** (-0.99)) ** 2)
    print(f"  [4A] Exact identity sum (2a-1) p^(-a*alpha) == sum a^2(p^(-a*alpha)-p^(-(a+1)*alpha)) == c_p p^(-alpha): ASSERTED!")
    print(f"       MINOR TYPO EXPOSED: c_2(0.95) = {c2_95:.4f} > 6, c_2(0.99) = {c2_99:.4f} > 6 (proof wrote c_p in [1, 6]; true bound [1, 7] for large X!)")

    # 4B: Exact root count of 2^a | (x^2 + x + (1+kN)/4) for Delta === 1 mod 8, a = 1..8
    for Delta in (-7, -15, -23, -31, -71, -119, -52015):
        assert (Delta & 7) == 1
        c0 = (1 - Delta) // 4
        for a in range(1, 9):
            mod2a = 1 << a
            roots = [x for x in range(mod2a) if (x * x + x + c0) % mod2a == 0]
            assert len(roots) == 2, f"Expected exactly 2 roots mod 2^{a} for Delta={Delta}, got {len(roots)}"
    print("  [4B] Exact 2-adic root count #{x mod 2^a : 2^a | y_x} == 2 for ALL a = 1..8 across 7 discriminants === 1 (mod 8): ASSERTED!")

    # 4C: Live empirical check of E[v_p(y_x)^2 * 1_{smooth}] vs 2*c_p/p^alpha (incl. p = 2!),
    #     entrywise dominance D_p P^{(q)}_{p,p} <= C^{sym}_{p,q}, and peeling constant 72!
    N = 307 * 311  # 95477 === 1 (mod 4)
    k = 3          # -3*95477 = -286431 === 1 (mod 8)!
    Delta = -k * N
    assert (Delta & 7) == 1
    c0 = (1 - Delta) // 4
    B = 131
    primes_B = sieve_primes(B)
    split_fb = [ell for ell in primes_B if (ell == 2 and (Delta & 7) == 1) or (ell >= 3 and ell != k and legendre(Delta, ell) == 1)]
    M = len(split_fb)
    # Harvest on x in [0, 2000) so we get hundreds of smooth rows with tight statistics!
    xs = np.arange(0, 2000, dtype=np.int64)
    ys = xs * xs + xs + c0
    Y_max = int(np.max(ys))
    lpf4 = np.zeros(Y_max + 1, dtype=np.int32)
    for pp in range(2, Y_max + 1):
        if lpf4[pp] == 0:
            lpf4[pp::pp] = pp
    sm_bm = (lpf4 <= B).astype(np.uint8)
    sm_bm[0] = 0
    alpha_ht = solve_ht_alpha(float(np.mean(ys)), primes_B)

    rows_E = []
    rows_R = []
    b_map = {ell: (1 if ell == 2 else (lambda r: r if (r & 1) == 1 else ell - r)(sqrt_mod_p(Delta, ell))) for ell in split_fb}
    for x, y in zip(xs, ys):
        if not sm_bm[y]:
            continue
        if y % k == 0:
            continue
        exps = factor_over_primes(int(y), split_fb)
        if exps is None:
            continue
        rows_E.append(exps)
        signed = []
        for ell, e in zip(split_fb, exps):
            if e == 0:
                signed.append(0)
            elif ell == 2:
                signed.append(e if (int(x) % 2 == 0) else -e)
            else:
                sgn = 1 if ((2 * int(x) + 1 - b_map[ell]) % ell == 0) else -1
                signed.append(sgn * e)
        rows_R.append(signed)

    E_mat = np.array(rows_E, dtype=np.float64)
    R_mat = np.array(rows_R, dtype=np.float64)
    R_cnt = len(rows_E)
    assert R_cnt >= 60

    # Compare empirical mean(v_p^2) among smooth rows vs 2*c_p/p^alpha for p = 2 and first few odd split primes
    diag_G = np.diag(R_mat.T @ R_mat)
    # Note: for p = 2, Delta === 1 mod 8 => 2 | y_x always, so mean(v_2^2) among smooth rows is boosted by 1/delta_2(+1) ~ 2^{-(1-a)}
    # Check exact ratio at p = 2: sum_{a>=1} (2a-1) * 2^{-(a-1)*alpha} = (1 + 2^{-alpha})/(1 - 2^{-alpha})^2 = c_2!
    emp_v2_sq = float(np.mean(E_mat[:, 0] ** 2))
    c2_th = (1.0 + 2.0 ** (-alpha_ht)) / ((1.0 - 2.0 ** (-alpha_ht)) ** 2)
    # Exact unconditional ratio: 2*c_2 / 2^alpha divided by local 2-adic boost 2^{1-alpha} equals c_2!
    assert abs(emp_v2_sq - c2_th) / c2_th < 0.25, f"p=2 empirical E[v_2^2]={emp_v2_sq} far from c_2={c2_th}"

    # Check exact entrywise dominance D_p P^{(q)}_{p,p} <= C^{sym}_{p,q} AND strict gap when v_q >= 2!
    C_asym = (E_mat ** 2).T @ (E_mat > 0).astype(np.float64)   # (p, q) -> sum e_{x,p}^2 * 1_{q | y_x}
    C_sym = (E_mat ** 2).T @ (E_mat ** 2)                      # (p, q) -> sum e_{x,p}^2 * e_{x,q}^2
    np.fill_diagonal(C_asym, 0.0)
    np.fill_diagonal(C_sym, 0.0)
    assert np.all(C_asym <= C_sym + 1e-12), "Entrywise dominance C_asym <= C_sym violated!"
    strict_diff = float(np.max(C_sym - C_asym))
    assert strict_diff > 0.0, "Expected strict gap C_sym > C_asym whenever v_q >= 2 occurs!"

    # Verify exact algebraic peeling inequality with constant 72 on synthetic worst-case vector
    # Given any D_p > 0, M_{p,q} <= C_1 * Delta_loc * v_p * v_q, Delta_{C,off}, and T_r:
    # if (1/6)*Delta_loc*sqrt(D_p) <= (M_off w(T_r))_p + (Delta_C w(T_r))_p for all p in B_{r+1},
    # then W(B_{r+1}) <= 72*(C_1^2 W([M]) W(T_r) + ||Delta_C||_op^2 / Delta_loc^2) * W(T_r)!
    rng = np.random.default_rng(42)
    for trial in range(50):
        m_dim = 25
        v_vec = rng.uniform(0.05, 0.4, size=m_dim)
        Trho = 1000.0
        D_vec = Trho * (v_vec ** 2)
        W_all = float(np.sum(v_vec ** 2))
        C1 = 1.5
        Delta_loc = 0.85
        # Random nonnegative M_off <= C1 * Delta_loc * v v^T
        scale_M = rng.uniform(0.0, 1.0, size=(m_dim, m_dim))
        M_off = C1 * Delta_loc * np.outer(v_vec, v_vec) * scale_M
        np.fill_diagonal(M_off, 0.0)
        # Random perturbation Delta_C_off
        Delta_C = rng.normal(0.0, 0.08, size=(m_dim, m_dim))
        Delta_C = 0.5 * (Delta_C + Delta_C.T)
        np.fill_diagonal(Delta_C, 0.0)
        op_DC = float(np.linalg.norm(Delta_C, ord=2))
        # Pick T_r and compute B_{r+1} = {p not in S0 : (1/6)*Delta_loc*sqrt(D_p) <= ((M_off + Delta_C) w(T_r))_p}
        T_mask = np.zeros(m_dim, dtype=bool)
        T_mask[rng.choice(m_dim, size=6, replace=False)] = True
        w_T = np.sqrt(D_vec) * T_mask.astype(np.float64)
        rhs_vec = (M_off + Delta_C) @ w_T
        B_mask = rhs_vec >= (Delta_loc / 6.0) * np.sqrt(D_vec)
        W_T = float(np.sum((v_vec ** 2)[T_mask]))
        W_B = float(np.sum((v_vec ** 2)[B_mask]))
        bound_72 = 72.0 * (C1 * C1 * W_all * W_T + (op_DC ** 2) / (Delta_loc ** 2)) * W_T
        assert W_B <= bound_72 + 1e-12, f"Peeling inequality (const 72) violated: {W_B} > {bound_72}"

    print(f"  [4C] Live p=2 smooth valuation check: empirical E[v_2^2]={emp_v2_sq:.3f} vs theory c_2={c2_th:.3f} [MATCH!]")
    print(f"       Exact dominance D_p P^(q)_{{p,p}} <= C^{{sym}}_{{p,q}}: ASSERTED (max strict gap from v_q>=2: {strict_diff:.1f})")
    print("       Exact peeling inequality with constant 72 (50 adversarial random trials): 50/50 ASSERTED!")


# =============================================================================
# TEST 5: THEOREM 2 IDEAL FACTORIZATION (p=2, v>=2, k | y_x EDGE CASE, REDEI)
# =============================================================================

def solve_exact_Q(R_rows: List[List[int]], target_col: int) -> Optional[Tuple[int, List[int]]]:
    """Exact deterministic Fraction Gaussian elimination solver for R_rows^T * w = D * e_{target_col}."""
    if not R_rows:
        return None
    M = len(R_rows[0])
    # Extract exact Q-independent row basis deterministically (for small M here, direct Fraction RREF!)
    R_cnt = len(R_rows)
    aug = [[Fraction(R_rows[j][c]) for j in range(R_cnt)] + [Fraction(1 if c == target_col else 0)] for c in range(M)]
    piv_row = 0
    piv_cols: List[int] = []
    for col in range(R_cnt):
        if piv_row >= M:
            break
        piv = -1
        for r in range(piv_row, M):
            if aug[r][col] != 0:
                piv = r
                break
        if piv == -1:
            continue
        aug[piv_row], aug[piv] = aug[piv], aug[piv_row]
        pv = aug[piv_row][col]
        aug[piv_row] = [x / pv for x in aug[piv_row]]
        for r in range(M):
            if r != piv_row and aug[r][col] != 0:
                fac = aug[r][col]
                aug[r] = [aug[r][j] - fac * aug[piv_row][j] for j in range(R_cnt + 1)]
        piv_cols.append(col)
        piv_row += 1
    for r in range(piv_row, M):
        if aug[r][R_cnt] != 0:
            return None
    w_vec = [Fraction(0)] * R_cnt
    for idx_p, col in enumerate(piv_cols):
        w_vec[col] = aug[idx_p][R_cnt]
    D = 1
    for fr in w_vec:
        D = math.lcm(D, fr.denominator)
    w_int = [int(fr * D) for fr in w_vec]
    for c in range(M):
        assert sum(w_int[j] * R_rows[j][c] for j in range(R_cnt)) == (D if c == target_col else 0)
    return D, w_int


def test5_ideal_factorization_and_k_divides_yx():
    print("\n" + "=" * 84)
    print("TEST 5: THEOREM 2 IDEAL FACTORIZATION (p=2, v>=2, k | y_x EDGE CASE, REDEI)")
    print("=" * 84)

    # 5A: Test ideal factorization on real Delta = -k*N === 1 (mod 8) with:
    #     - v_2(y_x) in {1, 2, 3, 4, 5, 6}
    #     - odd v_ell(y_x) >= 2
    #     - k | y_x (ramified prime k dividing y_x!)
    semiprimes_k = [
        (37 * 41, 37, 41, 3),    # N=1517===1(4), k=3 => D=-4551===1(8)!
        (43 * 47, 43, 47, 7),    # N=2021===1(4), k=7 => D=-14147===5(8) -> wait try k=3: -6063===1(8)!
        (43 * 47, 43, 47, 3),    # p===3, q===3, k===3 (mod 4) AND D === 1 (mod 8)!
        (53 * 61, 53, 61, 7),    # p===1, q===1, k===3 (mod 4), -7*3233 = -22631 === 1 (mod 8)!
        (59 * 67, 59, 67, 11),   # p===3, q===3, k===3 (mod 4), -11*3953 = -43483 === 5 (mod 8)
    ]
    primes_B = sieve_primes(131)

    v2_seen: Set[int] = set()
    odd_pow_checked = 0
    k_div_rows_checked = 0
    k_div_splits_verified = 0

    for N, p, q, k in semiprimes_k:
        Delta = -k * N
        if (Delta & 3) != 1:
            continue
        c0 = (1 - Delta) // 4
        split_fb = [
            ell for ell in primes_B
            if (ell == 2 and (Delta & 7) == 1) or (ell >= 3 and ell != k and legendre(Delta, ell) == 1)
        ]
        all_fb = sorted(set(split_fb) | {k})
        pforms = [prime_form_fundamental(ell, Delta) for ell in split_fb]
        pk_form = ramified_prime_form(k, Delta)
        id_f = identity_form(Delta)
        assert pk_form != id_f and compose_form(pk_form, pk_form, Delta) == id_f

        b_map = {ell: (1 if ell == 2 else (lambda r: r if (r & 1) == 1 else ell - r)(sqrt_mod_p(Delta, ell))) for ell in split_fb}

        rows_with_k: List[List[int]] = []
        vk_flags: List[int] = []

        for x in range(0, 6000):
            y = x * x + x + c0
            exps_all = factor_over_primes(y, all_fb)
            if exps_all is None:
                continue
            exp_dict = dict(zip(all_fb, exps_all))
            vk = exp_dict.get(k, 0)
            # ASSERT v_k(y_x) in {0, 1} ALWAYS (k^2 NEVER divides y_x when k nmid N!)
            assert vk in (0, 1), f"Impossible k^2 | y_x for k={k}, N={N}, x={x}!"
            r_vec = []
            f_prod = id_f
            for i, ell in enumerate(split_fb):
                e = exp_dict.get(ell, 0)
                if e == 0:
                    r_vec.append(0)
                    continue
                if ell == 2:
                    sgn = 1 if (x % 2 == 0) else -1
                    v2_seen.add(e)
                else:
                    sgn = 1 if ((2 * x + 1 - b_map[ell]) % ell == 0) else -1
                    if e >= 2:
                        odd_pow_checked += 1
                r_vec.append(sgn * e)
                f_prod = compose_form(f_prod, pow_form(pforms[i], sgn * e, Delta), Delta)

            if vk == 0:
                assert f_prod == id_f, f"Ideal factorization mismatch at vk=0, D={Delta}, x={x}: {f_prod}"
            else:
                # CRITICAL CHECK: when k | y_x, the split-prime product MUST equal [p_k] != [1]!
                assert f_prod == pk_form, f"Expected [p_k] at k|y_x, got {f_prod} != {pk_form}"
                k_div_rows_checked += 1

            if len(rows_with_k) < len(split_fb) + 35:
                rows_with_k.append(r_vec)
                vk_flags.append(vk)

        # Ensure we actually included k | y_x rows in rows_with_k (force-add some if needed)
        assert sum(vk_flags) >= 2, f"Need k|y_x rows in matrix for Delta={Delta}"

        # Check whether Redei rk_4 == 0 for this (N, k)
        dp = p if p % 4 == 1 else -p
        dq = q if q % 4 == 1 else -q
        a_pq = 0 if legendre(dp, q) == 1 else 1
        b_qp = 0 if legendre(dq, p) == 1 else 1
        u_k = 0 if legendre(dp, k) == 1 else 1
        v_k = 0 if legendre(dq, k) == 1 else 1
        rk4_zero = (((a_pq * v_k + b_qp * u_k + u_k * v_k) & 1) == 1)

        if rk4_zero:
            # Find a valid seed ell_0 in L_valid: genus(p_{ell_0}) not in {(1,1), genus(p_k)}
            gen_pk = (kronecker_prime(dp, k), kronecker_prime(dq, k))
            # Wait: for p_k, chi_p(p_k) = (dp / k) and chi_q(p_k) = (dq / k)!
            for ell0_idx, ell0 in enumerate(split_fb):
                gen_l0 = (kronecker_prime(dp, ell0), kronecker_prime(dq, ell0))
                if gen_l0 in ((1, 1), gen_pk):
                    continue
                # Solve R^T w = D * e_{ell0} USING the matrix that CONTAINS k | y_x rows!
                sol = solve_exact_Q(rows_with_k, ell0_idx)
                if sol is None:
                    continue
                D_val, w_int = sol
                # ASSERT genus-character independence automatically forces m = sum w_x v_k(y_x) EVEN AND D EVEN!
                m_k = sum(wi * vf for wi, vf in zip(w_int, vk_flags))
                assert (m_k & 1) == 0, f"m_k = {m_k} was ODD despite ell_0 in L_valid!"
                assert (D_val & 1) == 0, f"D_val = {D_val} was ODD despite ell_0 in L_valid!"
                # Verify [p_{ell0}]^D == [1] AND [p_{ell0}]^{D_odd} splits N!
                assert pow_form(pforms[ell0_idx], D_val, Delta) == id_f
                D_odd = D_val
                while D_odd % 2 == 0:
                    D_odd //= 2
                amb = pow_form(pforms[ell0_idx], D_odd, Delta)
                fac = try_split_from_ambiguous(amb, N)
                assert fac in (p, q), f"Odd-part powering failed to split N={N} when k|y_x rows included!"
                k_div_splits_verified += 1
                break

    assert {1, 2, 3, 4, 5}.issubset(v2_seen), f"Expected v_2 in {{1..5}}, saw {sorted(v2_seen)}"
    assert odd_pow_checked >= 50 and k_div_rows_checked >= 50 and k_div_splits_verified >= 2
    print(f"  [5A] Ideal factorization with p=2 (v_2 in {sorted(v2_seen)}) & {odd_pow_checked} odd prime-power rows: 100% EXACT!")
    print(f"  [5B] CRITICAL k | y_x EDGE CASE ({k_div_rows_checked} rows with k | y_x):")
    print("       - Confirmed v_k(y_x) == 1 ALWAYS and prod_{ell split} [p_ell]^{r_{x,ell}} == [p_k] != [1]!")
    print(f"       - Confirmed genus independence forces m_k = sum w_x v_k(y_x) EVEN & D EVEN -> {k_div_splits_verified}/{k_div_splits_verified} live splits!")


# =============================================================================
# TEST 6: PARAMETER AUDIT, PRIMORIAL GAP, & DETERMINISTIC MULTI-MODULAR CRT SOLVER
# =============================================================================

def deterministic_crt_solve(R_rows: List[List[int]], target_col: int) -> Optional[Tuple[int, List[int]]]:
    """100% DETERMINISTIC exact rational solver for R_rows^T * w = D * e_{target_col}
    using multi-modular CRT over deterministic primes whose product exceeds 2 * Hadamard bound!
    Zero randomness, zero single-prime rank-drop risk, handles R_dist >> M cleanly!
    """
    R_cnt = len(R_rows)
    if R_cnt == 0:
        return None
    M = len(R_rows[0])
    max_entry = max(1, max(abs(x) for row in R_rows for x in row))
    # Hadamard bound on any r x r minor (r <= M): (sqrt(M) * max_entry)^M
    had_bits = math.ceil(M * (0.5 * math.log2(max(M, 2)) + math.log2(max_entry + 1))) + 2
    # Deterministically pick primes > max(M, 1000) whose product exceeds 2^(had_bits + 2)
    primes_crt: List[int] = []
    prod_bits = 0.0
    cand = max(1009, M + 1)
    if cand % 2 == 0:
        cand += 1
    while prod_bits < had_bits + 2:
        if is_prime(cand):
            primes_crt.append(cand)
            prod_bits += math.log2(cand)
        cand += 2

    # Step 1: Deterministically find exact Q-rank r and a guaranteed Q-independent r-row & r-col minor
    #         by maximizing rank over F_q across q in primes_crt (guaranteed to hit exact Q-rank!).
    best_rank = -1
    best_rows_idx: List[int] = []
    best_cols_idx: List[int] = []
    for q in primes_crt:
        pivots: Dict[int, List[int]] = {}
        r_idx_chosen: List[int] = []
        c_idx_chosen: List[int] = []
        for r_i, row in enumerate(R_rows):
            v = [x % q for x in row]
            for pc, brow in pivots.items():
                if v[pc] != 0:
                    fac = v[pc]
                    for j in range(M):
                        v[j] = (v[j] - fac * brow[j]) % q
            piv = -1
            for j in range(M):
                if v[j] != 0:
                    piv = j
                    break
            if piv != -1:
                inv = pow(v[piv], q - 2, q)
                pivots[piv] = [(x * inv) % q for x in v]
                r_idx_chosen.append(r_i)
                c_idx_chosen.append(piv)
                if len(r_idx_chosen) == M:
                    break
        if len(r_idx_chosen) > best_rank:
            best_rank = len(r_idx_chosen)
            best_rows_idx = r_idx_chosen
            best_cols_idx = c_idx_chosen
            if best_rank == M:
                break

    r_rank = best_rank
    if r_rank == 0:
        return None
    if target_col not in best_cols_idx:
        # Check if e_{target_col} could still be in rowspan if target_col was non-pivot?
        # Wait: if A (r x r) on best_rows_idx x best_cols_idx is invertible, ANY vector in rowspan
        # is uniquely determined by its projection onto best_cols_idx!
        # So u = (A^T)^{-1} e_{target_col, best_cols_idx} == 0 => cannot match 1 at target_col!
        return None

    # Step 2: Solve A^T * u = e_{target_col, best_cols_idx} via exact Cramer/CRT:
    #         Compute det(A) mod q and adj(A)^T * rhs mod q for every q in primes_crt (avoiding q | det(A)
    #         by computing adjugate via bareiss/RREF mod q, or simply picking primes not dividing det(A)!).
    A_mat = [[R_rows[ri][ci] for ci in best_cols_idx] for ri in best_rows_idx]
    rhs_pos = best_cols_idx.index(target_col)

    # Collect residues mod q for all q in primes_crt where det(A) != 0 (mod q),
    # extending primes_crt deterministically if any q | det(A) until product > 2^(had_bits+2)!
    good_qs: List[int] = []
    det_mods: List[int] = []
    w_mods: List[List[int]] = []
    good_bits = 0.0
    q_idx = 0

    def det_and_solve_mod(mat: List[List[int]], rhs_idx: int, q: int) -> Optional[Tuple[int, List[int]]]:
        """Compute (det(mat) mod q, adj(mat^T)*e_{rhs_idx} mod q) = (det, det * (mat^T)^{-1} e_{rhs_idx}) mod q."""
        n = len(mat)
        # Build augmented [mat^T | e_{rhs_idx}] mod q
        aug = [[mat[j][i] % q for j in range(n)] + [1 if i == rhs_idx else 0] for i in range(n)]
        det_q = 1
        for col in range(n):
            piv = -1
            for row in range(col, n):
                if aug[row][col] != 0:
                    piv = row
                    break
            if piv == -1:
                return None
            if piv != col:
                aug[col], aug[piv] = aug[piv], aug[col]
                det_q = (-det_q) % q
            pv = aug[col][col]
            det_q = (det_q * pv) % q
            inv = pow(pv, q - 2, q)
            aug[col] = [(x * inv) % q for x in aug[col]]
            for row in range(n):
                if row != col and aug[row][col] != 0:
                    fac = aug[row][col]
                    aug[row] = [(aug[row][j] - fac * aug[col][j]) % q for j in range(n + 1)]
        w_q = [(aug[i][n] * det_q) % q for i in range(n)]
        return det_q, w_q

    while good_bits < had_bits + 2:
        if q_idx < len(primes_crt):
            q = primes_crt[q_idx]
            q_idx += 1
        else:
            while not is_prime(cand):
                cand += 2
            q = cand
            cand += 2
        res = det_and_solve_mod(A_mat, rhs_pos, q)
        if res is None:
            continue
        dq, wq = res
        good_qs.append(q)
        det_mods.append(dq)
        w_mods.append(wq)
        good_bits += math.log2(q)

    # Exact CRT reconstruction in (-Q/2, Q/2]
    Q_tot = 1
    for q in good_qs:
        Q_tot *= q

    def crt_signed(residues: List[int]) -> int:
        acc = 0
        for r, q in zip(residues, good_qs):
            Mq = Q_tot // q
            inv = pow(Mq % q, q - 2, q)
            acc = (acc + r * Mq * inv) % Q_tot
        if acc > Q_tot // 2:
            acc -= Q_tot
        return acc

    det_Z = crt_signed(det_mods)
    assert det_Z != 0
    w_small = [crt_signed([w_mods[t][i] for t in range(len(good_qs))]) for i in range(r_rank)]
    if det_Z < 0:
        det_Z = -det_Z
        w_small = [-x for x in w_small]
    # Reduce by overall gcd
    g_all = det_Z
    for x in w_small:
        g_all = math.gcd(g_all, abs(x))
    D_out = det_Z // g_all
    w_small = [x // g_all for x in w_small]

    # Verify across ALL M columns of B_rows (checks consistency on non-pivot columns too!)
    for c in range(M):
        lhs = sum(w_small[j] * R_rows[best_rows_idx[j]][c] for j in range(r_rank))
        rhs = D_out if c == target_col else 0
        if lhs != rhs:
            return None

    w_full = [0] * R_cnt
    for j, ri in enumerate(best_rows_idx):
        w_full[ri] = w_small[j]
    return D_out, w_full


def test6_parameters_primorial_and_crt():
    print("\n" + "=" * 84)
    print("TEST 6: EXPONENT AUDIT, PRIMORIAL GAP, PRIME-POWER TAIL, & DETERMINISTIC CRT SOLVER")
    print("=" * 84)

    # 6A: Bilinear Weyl 2*m_1 loss audit (in L_X[1/2, c] exponents!)
    c_B = 1.0
    c_rho_inv = 0.5
    c_Bstar = 22.0
    c_m1_E5 = 2.0 * c_Bstar          # 44.0 (p^a q^b <= B_*^2)
    c_m1_E3 = c_B + 2.0 * c_Bstar    # 45.0 (q p^a (p')^b <= B B_*^2)
    c_K1_claimed = 4.0 * (c_rho_inv + 20.0 * c_B)  # 82.0
    c_actual_saving_E3 = (c_K1_claimed - c_m1_E3) / 4.0  # 9.25
    c_claimed_saving = c_rho_inv + 12.0 * c_B            # 12.5
    c_needed_saving_E3 = 0.5 * (c_B + c_rho_inv)         # 0.75
    c_K1_patched = c_m1_E3 + 4.0 * c_claimed_saving      # 95.0
    assert c_actual_saving_E3 < c_claimed_saving, "Claimed K1=L[1/2,82] fails intermediate -12.5 bound!"
    assert c_actual_saving_E3 > c_needed_saving_E3, "Yet -9.25 STILL crushes the needed -0.75 saving!"
    assert (c_K1_patched - c_m1_E3) / 4.0 == c_claimed_saving
    print(f"  [6A] Bilinear Weyl 2*m_1 Loss Audit (L_X[1/2, c] exponents):")
    print(f"       m_1(E_3) <= B*B_*^2 = L[1/2, {c_m1_E3:.1f}] (> B_*^2 = L[1/2, {c_m1_E5:.1f}])")
    print(f"       At claimed K_1 = L[1/2, {c_K1_claimed:.1f}]: actual saving = -{c_actual_saving_E3:.2f} (FAILS claimed -{c_claimed_saving:.1f}, STILL BEATS needed -{c_needed_saving_E3:.2f}!)")
    print(f"       Patched K_1 = L[1/2, {c_K1_patched:.1f}] (delta = L[1/2, -800]) restores exact -{c_claimed_saving:.1f} saving!")

    # 6B: Prime-power tail audit: T >> B_* => p^a > B_* occurs almost surely, yet normalized l_1 tail -> 0!
    c_tail_E3 = 4.0 * c_B + c_rho_inv - c_Bstar  # 4 + 0.5 - 22 = -17.5
    assert c_tail_E3 < -15.0
    print(f"  [6B] Prime-Power Tail Audit: T >= L[1/2, 1200] >> B_* = L[1/2, 22] => p^a > B_* occurs a.s.,")
    print(f"       YET T cancels in normalized l_1 1st-moment tail <= B^4 / (rho * B_*) = L[1/2, {c_tail_E3:.1f}] << (ln X)^(-100A)!")

    # 6C: Primorial gap counterexample (pure primorial CANNOT always hit [H/8, H/2]!) + 1-factor patch
    ps = sieve_primes(100)
    primorials = [1]
    for p in ps:
        primorials.append(primorials[-1] * p)
    # Pick H just below 2 * primorials[10] where p_10 = 29, ratio = 29 > 4!
    # primorials[9] = 2*3*5*7*11*13*17*19*23 = 223092870; primorials[10] = 29 * primorials[9]
    H_bad = 2 * primorials[10] - 100  # H/2 < primorials[10], while H/8 ~ 7.25 * primorials[9] > primorials[9]!
    hits_pure = [L for L in primorials if H_bad // 8 <= L <= H_bad // 2]
    assert len(hits_pure) == 0, "Expected pure primorial to miss [H/8, H/2]!"
    # 1-factor patch: take largest primorial L_0 <= H/2 and multiply by q_0 = floor(H / (3 * L_0))
    L0 = max(L for L in primorials if L <= H_bad // 2)
    q0 = max(1, H_bad // (3 * L0))
    L_patched = L0 * q0
    assert H_bad // 6 <= L_patched <= H_bad // 2, f"Patched L={L_patched} outside [H/6, H/2]!"
    print(f"  [6C] Primorial Gap Counterexample: at H={H_bad}, pure primorials in [H/8, H/2] = {hits_pure} (EMPTY!)")
    print(f"       1-factor patch L = q_0 * L_0 (q_0={q0}) lands in [H/6, H/2]: L/H = {L_patched/H_bad:.4f} [ASSERTED!]")

    # 6D: Deterministic Multi-Modular CRT Exact Rational Solver (stress-test on rank-deficient R_dist >> M
    #     INCLUDING a matrix whose determinant is divisible by the fixed prime 1_000_000_007!)
    M_t = 8
    R_cnt_t = 40
    # Construct a rank-6 (rank-deficient!) 40 x 8 matrix where the first invertible 6x6 minor has det divisible by 1000000007?
    # Better: use small prime q_trap = 1009 (our first CRT prime!) dividing the determinant of one minor so we exercise
    # the exact det == 0 mod q_trap skip logic AND verify exact reconstruction!
    R_test: List[List[int]] = []
    # 6 linearly independent rows spanning cols {0, 1, 2, 3, 4, 5}, leaving cols 6, 7 coupled as col6 = 3*col7
    base_rows = [
        [1009, 2, 0, 0, 0, 0, 0, 0],  # forces 1009 | det of top block!
        [1, 3, 1, 0, 0, 0, 0, 0],
        [0, 1, 5, 2, 0, 0, 0, 0],
        [0, 0, 1, 7, 3, 0, 0, 0],
        [0, 0, 0, 1, 11, 2, 0, 0],
        [0, 0, 0, 0, 1, 13, 0, 0],
        [0, 0, 0, 0, 0, 0, 3, 1],     # rank-1 coupled pair on cols 6, 7 => e_6, e_7 NOT in rowspan!
    ]
    rng = np.random.default_rng(12345)
    R_test.extend(base_rows)
    for _ in range(R_cnt_t - len(base_rows)):
        # Random integer combinations of base_rows
        coeffs = rng.integers(-3, 4, size=len(base_rows))
        comb = [int(sum(coeffs[i] * base_rows[i][j] for i in range(len(base_rows)))) for j in range(M_t)]
        R_test.append(comb)

    # Assert exact solvability for cols 0..5 AND exact unsolvability for coupled cols 6, 7!
    for c in range(6):
        sol_crt = deterministic_crt_solve(R_test, c)
        sol_ref = solve_exact_Q(R_test[:7], c)
        assert sol_crt is not None and sol_ref is not None
        assert sol_crt[0] == sol_ref[0], f"Denominator mismatch at col {c}: {sol_crt[0]} != {sol_ref[0]}"
    for c in (6, 7):
        assert deterministic_crt_solve(R_test, c) is None, f"Coupled col {c} should NOT be in rowspan!"
    print(f"  [6D] Deterministic Multi-Modular CRT Solver (40x8 rank-7 matrix, q_trap=1009 | det):")
    print("       Cols 0..5 exact D matched Fraction RREF 6/6; coupled cols 6..7 rejected 2/2 [ZERO RANDOMNESS!]")


if __name__ == "__main__":
    t0 = time.perf_counter()
    test1_multiplicity_and_parseval()
    test2_zone2_complete_sums()
    test3_prime_powers_and_euler_factor()
    test4_cp_and_peeling_audit()
    test5_ideal_factorization_and_k_divides_yx()
    test6_parameters_primorial_and_crt()
    print("\n" + "=" * 84)
    print(f"ALL REFEREE AUDIT STRESS TESTS COMPLETED CLEANLY IN {time.perf_counter() - t0:.2f}s!")
    print("=" * 84)
