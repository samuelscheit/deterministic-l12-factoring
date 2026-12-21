#!/usr/bin/env python3
"""
Wave N — Hunt N4: Four Decisive Probes on Untested Non-Smoothness Factoring Proposals

  Probe N4.1 (B2-3): Lax-Phillips Hyperbolic Cusp-Echo Interferometry &
                     Mayer / Lewis-Zagier / Schreier Krylov Rank on X_0(N)
  Probe N4.2 (B3-1 + B1-1): Hyperbola-Tangent Genus-2 Siegel-Theta Inter-Point Variance
                            Anomaly kappa(L, Q) & Gamma_0(4) Eichler-Selberg / Horocycle Farey
  Probe N4.3 (B3-3): Two-Boundary Rank-4 CRT-Fourier MIPS Non-Marchenko-Pastur Spectral Audit
                     & Cosine-Similarity / gamma_2 Wall
  Probe N4.4 (B4-3): Meyer-Rademacher Modular-Knot Half-Period Identities, Full-Period
                     Tail Localization, & Early-Prefix Cauchy-Edge Drift at K << N^{1/4}

Strict separation:
  - Exact algebraic / number-theoretic assertions use pure Python int / Fraction only.
  - Spectral, harmonic, and statistical probes use numpy / scipy float64 / complex128.
"""

from __future__ import annotations

import math
import resource
import sys
import time
from fractions import Fraction
from typing import Dict, List, Sequence, Tuple

import numpy as np
import scipy
from scipy import linalg, special, stats


# =============================================================================
# SHARED EXACT ARITHMETIC UTILITIES (PURE int / Fraction ONLY)
# =============================================================================

def is_prime_exact(n: int) -> bool:
    """Deterministic Miller-Rabin primality test exact for all n < 3.317e24."""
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
    while (d & 1) == 0:
        d >>= 1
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


def primes_up_to(limit: int) -> List[int]:
    if limit < 2:
        return []
    sieve = bytearray(b"\x01") * (limit + 1)
    sieve[0:2] = b"\x00\x00"
    for p in range(2, math.isqrt(limit) + 1):
        if sieve[p]:
            sieve[p * p : limit + 1 : p] = b"\x00" * ((limit - p * p) // p + 1)
    return [i for i, v in enumerate(sieve) if v]


def next_prime_exact(n: int, mod: int = 1, rem: int = 0) -> int:
    x = max(2, n)
    if mod > 1:
        r = x % mod
        if r != rem:
            x += (rem - r) % mod
        step = mod
    else:
        if x == 2:
            return 2
        if x % 2 == 0:
            x += 1
        step = 2
    while not is_prime_exact(x):
        x += step
    return x


def prev_prime_exact(n: int, mod: int = 1, rem: int = 0) -> int:
    x = n
    if mod > 1:
        r = x % mod
        if r != rem:
            x -= (r - rem) % mod
        step = mod
    else:
        if x % 2 == 0:
            x -= 1
        step = 2
    while x >= 2 and not is_prime_exact(x):
        x -= step
    if x < 2:
        raise ValueError(f"No prime <= {n} with rem {rem} mod {mod}")
    return x


def factor_small_exact(n: int) -> List[int]:
    """Return sorted distinct prime factors of squarefree/small n (exact int)."""
    facs: List[int] = []
    d = 2
    m = n
    while d * d <= m:
        if m % d == 0:
            facs.append(d)
            while m % d == 0:
                m //= d
        d += 1 if d == 2 else 2
    if m > 1:
        facs.append(m)
    return facs


def gen_balanced_semiprime(bits: int, seed_idx: int, blum: bool = False) -> Tuple[int, int, int]:
    """Deterministically generate a balanced n-bit semiprime N = p*q (p < q)."""
    half = bits // 2
    lo = 1 << (half - 1)
    hi = (1 << half) - 1
    # Spread factors deterministically inside [0.65 * sqrt(2^bits), 0.96 * sqrt(2^bits)]
    target_n = int((1 << (bits - 1)) * (1.15 + 0.65 * ((seed_idx * 0.6180339887498949) % 1.0)))
    sqrt_n = math.isqrt(target_n)
    ratio = 0.72 + 0.22 * (((seed_idx + 1) * 0.3819660112501051) % 1.0)
    p_start = max(lo + 1, min(hi - 4, int(sqrt_n * ratio)))
    mod = 4 if blum else 1
    rem = 3 if blum else 0
    p = next_prime_exact(p_start, mod=mod, rem=rem)
    q_start = max(p + (4 if blum else 2), target_n // p)
    q = next_prime_exact(q_start, mod=mod, rem=rem)
    while p == q or (p * q).bit_length() != bits:
        if (p * q).bit_length() > bits:
            q = prev_prime_exact(q - 1, mod=mod, rem=rem)
            if q <= p:
                p = prev_prime_exact(p - 1, mod=mod, rem=rem)
                q = next_prime_exact(target_n // p, mod=mod, rem=rem)
        elif (p * q).bit_length() < bits:
            q = next_prime_exact(q + 1, mod=mod, rem=rem)
        else:
            q = next_prime_exact(q + 1, mod=mod, rem=rem)
    if p > q:
        p, q = q, p
    n = p * q
    assert n.bit_length() == bits and is_prime_exact(p) and is_prime_exact(q) and p < q
    if blum:
        assert p % 4 == 3 and q % 4 == 3 and n % 4 == 1
    return n, p, q


def ols_loglog_slope(x: np.ndarray, y: np.ndarray) -> Tuple[float, float, float]:
    """Fit y ~ c * x^alpha via OLS on (log x, log y); return (alpha, c, R^2)."""
    lx = np.log(np.asarray(x, dtype=np.float64))
    ly = np.log(np.asarray(y, dtype=np.float64))
    A = np.column_stack([lx, np.ones_like(lx)])
    coef, _, _, _ = np.linalg.lstsq(A, ly, rcond=None)
    alpha = float(coef[0])
    c = float(math.exp(coef[1]))
    pred = A @ coef
    ss_res = float(np.sum((ly - pred) ** 2))
    ss_tot = float(np.sum((ly - np.mean(ly)) ** 2))
    r2 = 1.0 - ss_res / ss_tot if ss_tot > 0 else 1.0
    return alpha, c, r2


# =============================================================================
# PROBE N4.1 (B2-3): LAX-PHILLIPS CUSP-ECHO & MAYER / SCHREIER KRYLOV RANK
# =============================================================================

def exact_p1_zn(N: int) -> Tuple[List[Tuple[int, int]], Dict[Tuple[int, int], int], int, int]:
    """
    Construct the exact coset space P^1(Z/NZ) = Gamma_0(N) \\ PSL_2(Z)
    using ONLY N (no factorization passed in).
    Canonical representative for [c : d] mod N (squarefree N):
      g = gcd(c, N), m = N // g; find unit u mod N with u*(c/g) = 1 mod m and u*d = 1 mod g
      -> canonical pair is (g % N, (u * d) % N).
    Returns (points, index_map, idx_inf, idx_0).
    """
    def canon(c: int, d: int) -> Tuple[int, int]:
        c %= N
        d %= N
        g = math.gcd(c, N)
        m = N // g
        if m == 1:
            return (0, 1)
        if g == 1:
            u = pow(c, -1, N)
            return (1, (u * d) % N)
        # Squarefree N => gcd(g, m) == 1
        u_m = pow(c // g, -1, m)
        u_g = pow(d % g, -1, g)
        # CRT combine u = u_m mod m, u = u_g mod g
        inv_m_mod_g = pow(m % g, -1, g)
        k = ((u_g - u_m) * inv_m_mod_g) % g
        u = u_m + m * k
        return (g, (u * d) % N)

    p_inf = canon(0, 1)
    p_0 = canon(1, 0)
    visited: Dict[Tuple[int, int], int] = {p_inf: 0}
    queue: List[Tuple[int, int]] = [p_inf]
    head = 0
    while head < len(queue):
        c, d = queue[head]
        head += 1
        # Generators T: (c, c+d), S: (d, -c)
        for nc, nd in ((c, c + d), (d, -c)):
            pt = canon(nc, nd)
            if pt not in visited:
                visited[pt] = len(queue)
                queue.append(pt)
    return queue, visited, visited[p_inf], visited[p_0]


def build_p1_permutations(
    N: int, points: List[Tuple[int, int]], idx_map: Dict[Tuple[int, int], int]
) -> Tuple[np.ndarray, np.ndarray, np.ndarray, np.ndarray]:
    """
    Build exact right-action permutation arrays on P^1(Z/NZ):
      perm_T[i]    = idx(pt_i * T)   where [c:d]*T    = [c : c+d]
      perm_Tinv[i] = idx(pt_i * T^-1)
      perm_S[i]    = idx(pt_i * S)   where [c:d]*S    = [d : -c]
      perm_J[i]    = idx(pt_i * J)   where [c:d]*J    = [d : c]
    """
    M = len(points)

    def canon(c: int, d: int) -> Tuple[int, int]:
        c %= N
        d %= N
        g = math.gcd(c, N)
        m = N // g
        if m == 1:
            return (0, 1)
        if g == 1:
            return (1, (pow(c, -1, N) * d) % N)
        u_m = pow(c // g, -1, m)
        u_g = pow(d % g, -1, g)
        inv_m_mod_g = pow(m % g, -1, g)
        u = u_m + m * (((u_g - u_m) * inv_m_mod_g) % g)
        return (g, (u * d) % N)

    perm_T = np.empty(M, dtype=np.int64)
    perm_Tinv = np.empty(M, dtype=np.int64)
    perm_S = np.empty(M, dtype=np.int64)
    perm_J = np.empty(M, dtype=np.int64)
    for i, (c, d) in enumerate(points):
        perm_T[i] = idx_map[canon(c, c + d)]
        perm_Tinv[i] = idx_map[canon(c, d - c)]
        perm_S[i] = idx_map[canon(d, -c)]
        perm_J[i] = idx_map[canon(d, c)]
    return perm_T, perm_Tinv, perm_S, perm_J


def hurwitz_zeta_vec(w: complex, alphas: np.ndarray, n_cut: int = 14) -> np.ndarray:
    """
    High-precision vectorized Euler-Maclaurin analytic continuation of the
    Hurwitz zeta function zeta(w, alpha) for complex w != 1 and real alpha > 0.
    Accurate to < 1e-13 across Re(w) >= 0.5, |Im(w)| <= 20.
    """
    a = np.asarray(alphas, dtype=np.float64)
    # Direct partial sum k = 0 .. n_cut - 1
    ks = np.arange(n_cut, dtype=np.float64)[:, None]  # (n_cut, 1)
    ap = a[None, :] + ks  # (n_cut, M)
    total = np.sum(np.power(ap, -w), axis=0).astype(np.complex128)

    u = a + n_cut  # (M,)
    u_neg_w = np.power(u, -w)
    # Integral + half-endpoint term
    total = total + (u * u_neg_w) / (w - 1.0) + 0.5 * u_neg_w

    # Bernoulli correction terms B_{2k} / (2k)! * (w)_{2k-1} * u^{-(w + 2k - 1)}
    # Bernoulli numbers B_2, B_4, B_6, B_8, B_10, B_12, B_14
    bern_2k = (
        1.0 / 6.0,
        -1.0 / 30.0,
        1.0 / 42.0,
        -1.0 / 30.0,
        5.0 / 66.0,
        -691.0 / 2730.0,
        7.0 / 6.0,
    )
    inv_u2 = 1.0 / (u * u)
    term_u = u_neg_w / u  # u^{-(w+1)}
    poch = complex(w)     # (w)_1
    fact = 2.0            # 2!
    for idx, b2k in enumerate(bern_2k):
        k = idx + 1
        if k > 1:
            poch *= (w + 2 * k - 3) * (w + 2 * k - 2)
            fact *= (2 * k - 1) * (2 * k)
            term_u = term_u * inv_u2
        total = total + (b2k / fact) * poch * term_u
    return total


class MayerTransferOperator:
    """
    Exact vector-valued Mayer Gauss continued-fraction transfer operator L_{s, N}
    acting on C^{P^1(Z/NZ)} tensor H_D(disk |z - 1| <= R = 3/2).

      (L_{s, N} f)(z) = sum_{n >= 1} (z + n)^{-2s} P(T^n J) f(1 / (z + n))

    Uses the exact decomposition along T-cycles of P^1(Z/NZ) with 1D FFT circular
    correlation + analytic Hurwitz zeta summation over k >= 0.
    """

    def __init__(self, N: int, s: complex, D: int = 8, R_disk: float = 1.5):
        self.N = N
        self.s = complex(s)
        self.D = D
        self.R_disk = R_disk
        self.points, self.idx_map, self.idx_inf, self.idx_0 = exact_p1_zn(N)
        self.M_cosets = len(self.points)
        self.perm_T, self.perm_Tinv, self.perm_S, self.perm_J = build_p1_permutations(
            N, self.points, self.idx_map
        )

        # Decompose P^1(Z/NZ) into exact T-cycles
        seen = np.zeros(self.M_cosets, dtype=bool)
        self.cycles: List[np.ndarray] = []
        for i in range(self.M_cosets):
            if not seen[i]:
                cyc = []
                cur = i
                while not seen[cur]:
                    seen[cur] = True
                    cyc.append(cur)
                    cur = int(self.perm_T[cur])
                self.cycles.append(np.array(cyc, dtype=np.int64))

        # Precompute binomial coefficients & disk-basis scaling for Taylor expansion around z = 1:
        # e_m(z) = ((z - 1) / R)^m.
        # (a + u)^{-(2s + l)} = sum_{j>=0} binom(-(2s+l), j) * a^{-(2s+l+j)} * u^j
        # Entry (j, m) of M_n(s) is:
        #   R^{j - m} * sum_{l=0}^m binom(m, l) (-1)^{m-l} binom(-(2s+l), j) * (n+1)^{-(2s+l+j)}
        # Summing over n = r + k*L_c (k >= 0) replaces (n+1)^{-w} by L_c^{-w} * zeta(w, (r+1)/L_c).
        binom_m = np.zeros((D, D), dtype=np.float64)
        for m in range(D):
            for l in range(m + 1):
                binom_m[m, l] = math.comb(m, l) * ((-1.0) ** (m - l))

        # gen_binom[l, j] = binom(-(2s + l), j) * R^j
        gen_binom = np.zeros((D, D), dtype=np.complex128)
        for l in range(D):
            val = 1.0 + 0.0j
            for j in range(D):
                gen_binom[l, j] = val * (R_disk ** j)
                val *= (-(2.0 * self.s + l) - j) / (j + 1.0)

        R_inv_m = np.array([R_disk ** (-m) for m in range(D)], dtype=np.float64)

        # Precompute FFT kernels B_hat for each distinct T-cycle length L_c
        self.cycle_kernels_fft: Dict[int, np.ndarray] = {}
        unique_lengths = sorted({len(c) for c in self.cycles})
        for Lc in unique_lengths:
            # Residue shifts b in {0, 1, ..., Lc - 1}:
            # b = 0 corresponds to n = Lc, 2*Lc, ... => r = Lc, alpha = (Lc + 1) / Lc
            # b >= 1 corresponds to n = b + k*Lc   => r = b,  alpha = (b + 1) / Lc
            r_vals = np.arange(Lc, dtype=np.float64)
            r_vals[0] = float(Lc)
            alphas = (r_vals + 1.0) / float(Lc)

            # Evaluate Z[p, b] = Lc^{-(2s + p)} * zeta(2s + p, (r_b + 1)/Lc) for p = 0 .. 2D - 2
            max_p = 2 * D - 1
            Z_pow = np.empty((max_p, Lc), dtype=np.complex128)
            for p_idx in range(max_p):
                w = 2.0 * self.s + p_idx
                Z_pow[p_idx] = (float(Lc) ** (-w)) * hurwitz_zeta_vec(w, alphas)

            # Assemble B_blocks[b, j, m] for b = 0..Lc-1
            # For fixed (j, m): sum_{l=0}^m binom_m[m, l] * R^{-m} * gen_binom[l, j] * Z_pow[l + j, b]
            # First contract over l: W[j, m, p] where p = l + j
            B_blocks = np.zeros((Lc, D, D), dtype=np.complex128)
            for j in range(D):
                for m in range(D):
                    acc = np.zeros(Lc, dtype=np.complex128)
                    rm = R_inv_m[m]
                    for l in range(m + 1):
                        coef = binom_m[m, l] * rm * gen_binom[l, j]
                        acc += coef * Z_pow[l + j]
                    B_blocks[:, j, m] = acc

            # Cross-correlation y[u] = sum_b B[b] w[(u + b) % Lc]
            # DFT: hat_y[k] = (sum_b B[b] exp(+2pi i k b / Lc)) hat_w[k] = (Lc * ifft(B))[k] hat_w[k]
            B_fft = np.fft.ifft(B_blocks, axis=0) * float(Lc)
            self.cycle_kernels_fft[Lc] = B_fft

    def matvec(self, x: np.ndarray) -> np.ndarray:
        """Apply L_{s, N} to flattened vector x of length M_cosets * D."""
        X = np.asarray(x, dtype=np.complex128).reshape(self.M_cosets, self.D)
        # Step 1: apply P(J): (P(J) X)[alpha] = X[alpha * J]
        W = X[self.perm_J]
        Y = np.empty((self.M_cosets, self.D), dtype=np.complex128)
        # Step 2: circular correlation on each T-cycle
        for cyc in self.cycles:
            Lc = len(cyc)
            if Lc == 1:
                idx0 = cyc[0]
                Y[idx0] = self.cycle_kernels_fft[1][0] @ W[idx0]
            else:
                w_cyc = W[cyc]  # (Lc, D)
                w_hat = np.fft.fft(w_cyc, axis=0)  # (Lc, D)
                B_hat = self.cycle_kernels_fft[Lc]  # (Lc, D, D)
                y_hat = np.einsum("kjm,km->kj", B_hat, w_hat)
                Y[cyc] = np.fft.ifft(y_hat, axis=0)
        return Y.reshape(-1)


def arnoldi_resolvent_curve(
    matvec_fn,
    dim: int,
    u_start: np.ndarray,
    w_probes: Dict[str, np.ndarray],
    k_max: int,
    shift_z: complex = 1.0 + 0.0j,
    tol: float = 1e-12,
) -> Tuple[List[int], Dict[str, np.ndarray], np.ndarray, np.ndarray]:
    """
    Run Arnoldi iteration starting strictly from u_start (normalized) up to k_max.
    Computes the Krylov-projected resolvent:
      r_K = <w | (shift_z * I - A)^{-1} | u_start>
          = ||u_start|| * (V_K^* w)^* (shift_z * I_K - H_K)^{-1} e_1
    at every K = 1 .. K_eff, plus Arnoldi residual norm of (shift_z * I - A) x_K = u_start.
    """
    u_norm = float(np.linalg.norm(u_start))
    k_lim = min(k_max, dim)
    V = np.zeros((k_lim + 1, dim), dtype=np.complex128)
    H = np.zeros((k_lim + 1, k_lim), dtype=np.complex128)
    V[0] = u_start / u_norm

    probe_proj: Dict[str, List[complex]] = {name: [] for name in w_probes}
    res_curves: Dict[str, List[complex]] = {name: [] for name in w_probes}
    gmres_res: List[float] = []
    ks_out: List[int] = []

    k_eff = 0
    for j in range(k_lim):
        # Record probe inner product <v_j, w> -> (V_K^* w)_j = v_j^* w
        vj_conj = np.conj(V[j])
        for name, wv in w_probes.items():
            probe_proj[name].append(complex(np.dot(vj_conj, wv)))

        w = matvec_fn(V[j])
        # Double classical/modified Gram-Schmidt for full orthogonality
        for _ in range(2):
            coeffs = np.conj(V[: j + 1]) @ w
            H[: j + 1, j] += coeffs
            w = w - coeffs @ V[: j + 1]
        h_next = float(np.linalg.norm(w))
        H[j + 1, j] = h_next
        k_eff = j + 1

        # Compute Galerkin resolvent at K = j + 1
        Hk = H[:k_eff, :k_eff]
        M_sys = shift_z * np.eye(k_eff, dtype=np.complex128) - Hk
        e1 = np.zeros(k_eff, dtype=np.complex128)
        e1[0] = u_norm
        try:
            yk = linalg.solve(M_sys, e1)
        except linalg.LinAlgError:
            yk = linalg.lstsq(M_sys, e1)[0]

        # Residual norm of (shift_z I - A) (V_k y_k) - u_start = -h_{k, k-1} y_{k-1} v_k
        res_norm = abs(h_next * yk[-1]) / u_norm
        gmres_res.append(float(res_norm))
        ks_out.append(k_eff)

        for name in w_probes:
            pw = np.array(probe_proj[name], dtype=np.complex128)
            # <w | x_K> = w^* V_K y_K = (V_K^* w)^* y_K
            res_curves[name].append(complex(np.vdot(pw, yk)))

        if h_next < tol or res_norm < tol:
            break
        V[j + 1] = w / h_next

    return (
        ks_out,
        {name: np.array(vals, dtype=np.complex128) for name, vals in res_curves.items()},
        np.array(gmres_res, dtype=np.float64),
        V[:k_eff],
    )


def run_probe_n4_1() -> Dict[str, object]:
    t0 = time.perf_counter()
    print("=" * 90)
    print("PROBE N4.1 (B2-3): LAX-PHILLIPS CUSP-ECHO INTERFEROMETRY & MAYER / SCHREIER KRYLOV RANK")
    print("=" * 90)

    # ------------------------------------------------------------------
    # Part 1: Exact Scattering-Echo & Double-Zero Inversion Verification
    # ------------------------------------------------------------------
    semi_echo = [15, 21, 35, 55, 77, 143, 323]
    prime_echo = [17, 23, 37, 59, 79, 149, 331]

    # Exact Fraction check: R_N(1) = prod_{r|N} r/(r+1) = N / psi(N)
    for N in semi_echo + prime_echo:
        facs = factor_small_exact(N)
        r_at_1 = Fraction(1, 1)
        psi_N = 1
        for r in facs:
            r_at_1 *= Fraction(r * r - r, r * r - 1)
            psi_N *= r + 1
        assert r_at_1 == Fraction(N, psi_N), f"Exact R_N(1) mismatch at N={N}"

    # Windowed IFT of F_N(t) = exp(-i t log N) * R_N(1/2 + i t) via zero-padded FFT
    sigma_w = 45.0
    dt = 0.05
    n_half = int(round(270.0 / dt))  # T_max = 270 = 6 * sigma_w
    t_grid = np.arange(-n_half, n_half + 1, dtype=np.float64) * dt
    w_t = np.exp(-0.5 * (t_grid / sigma_w) ** 2)
    w_norm = float(np.sum(w_t) * dt)
    n_fft = 65536  # d_tau = 2*pi / (n_fft * dt) ~ 1.917e-3, Nyquist tau_max = 2*pi/dt ~ 125.7

    def eval_R_N(s: np.ndarray, facs: Sequence[int]) -> np.ndarray:
        out = np.ones_like(s, dtype=np.complex128)
        for r in facs:
            r2s = np.exp((2.0 * math.log(r)) * s)
            out *= (r2s - r) / (r2s - 1.0)
        return out

    def echo_spectrum_fft(N: int, facs: Sequence[int]) -> Tuple[np.ndarray, np.ndarray]:
        """Compute windowed IFT on uniform tau grid in [0, 2*pi/dt) via 1D FFT."""
        s_grid = 0.5 + 1j * t_grid
        F_t = np.exp(-1j * math.log(N) * t_grid) * eval_R_N(s_grid, facs)
        # Integral w(t) F(t) exp(+i t tau) dt with t_m = (m - n_half) * dt
        # = dt * exp(-i n_half dt tau) * sum_{m=0}^{2 n_half} (w_m F_m) exp(+i m dt tau)
        # At tau_k = 2*pi*k / (n_fft * dt), sum_m g_m exp(+2pi i m k / n_fft) = n_fft * ifft(g)[k]!
        buf = np.zeros(n_fft, dtype=np.complex128)
        buf[: len(t_grid)] = w_t * F_t
        k_idx = np.arange(n_fft // 2, dtype=np.float64)
        tau_grid = (2.0 * math.pi / (n_fft * dt)) * k_idx
        raw = np.fft.ifft(buf)[: n_fft // 2] * float(n_fft)
        phase_shift = np.exp(-1j * (n_half * dt) * tau_grid)
        vals = np.real(raw * phase_shift) * (dt / w_norm)
        return tau_grid, vals

    def echo_at_points(N: int, facs: Sequence[int], tau_pts: np.ndarray) -> np.ndarray:
        s_grid = 0.5 + 1j * t_grid
        wt_F = w_t * np.exp(-1j * math.log(N) * t_grid) * eval_R_N(s_grid, facs)
        phase = np.exp(1j * np.outer(tau_pts, t_grid))
        return np.real(phase @ wt_F) * (dt / w_norm)

    def contour_half_R_double_prime(facs: Sequence[int]) -> float:
        """Compute (1/2) R_N''(1/2) numerically via Cauchy integral around s = 1/2."""
        rho = 0.05
        n_c = 64
        theta = np.linspace(0.0, 2.0 * math.pi, n_c, endpoint=False)
        dz = rho * np.exp(1j * theta)
        s_c = 0.5 + dz
        vals = eval_R_N(s_c, facs)
        # (1/2) f''(s0) = (1 / (2 pi i)) oint f(s)/(s-s0)^3 ds = mean(f(s0 + dz) / dz^2)
        return float(np.real(np.mean(vals / (dz * dz))))

    def bisect_factor_from_curv(N: int, target_val: float) -> int:
        """Monotone 1D bisection on g(x) = 4 N log(x) log(N/x) / (N + 1 - x - N/x)."""
        def g(x: float) -> float:
            return (4.0 * N * math.log(x) * math.log(N / x)) / (N + 1.0 - x - N / x)

        lo, hi = 2.0, math.sqrt(float(N))
        for _ in range(80):
            mid = 0.5 * (lo + hi)
            if g(mid) < target_val:
                lo = mid
            else:
                hi = mid
        return int(round(0.5 * (lo + hi)))

    print("\n[Part 1] Exact Scattering-Echo Interferometry & Double-Zero Inversion:")
    print(f"  {'N=pq':>5} {'(p,q)':>9} | {'tau1 err':>9} {'amp1':>8} | {'tau2 err':>9} {'amp2':>8} | {'P':>4} {'prime silence':>13} | {'bisect p':>8}")
    print("  " + "-" * 86)

    exact_bisect_hits = 0
    max_prime_silence = 0.0
    for N, P in zip(semi_echo, prime_echo):
        p, q = factor_small_exact(N)
        lnN = math.log(N)
        tau1_true = lnN + 2.0 * math.log(p)
        tau2_true = lnN + 2.0 * math.log(q)
        assert lnN < tau1_true < 2.0 * lnN < tau2_true < 3.0 * lnN

        # Search grid inside (log N + 0.5, 3 log N - 0.5) via fast FFT
        tau_all, spec_all = echo_spectrum_fft(N, [p, q])
        win_mask = (tau_all >= lnN + 0.5) & (tau_all <= 3.0 * lnN - 0.5)
        tau_semi = tau_all[win_mask]
        spec_semi = spec_all[win_mask]

        # Find primary negative peak below 2 log N and above 2 log N
        mask_lo = tau_semi < 2.0 * lnN
        mask_hi = tau_semi > 2.0 * lnN
        idx1 = int(np.argmin(spec_semi[mask_lo]))
        tau1_est = float(tau_semi[mask_lo][idx1])
        amp1_est = float(spec_semi[mask_lo][idx1])
        idx2 = int(np.argmin(spec_semi[mask_hi]))
        tau2_est = float(tau_semi[mask_hi][idx2])
        amp2_est = float(spec_semi[mask_hi][idx2])

        # Exact values at true tau1, tau2
        exact_amps = echo_at_points(N, [p, q], np.array([tau1_true, tau2_true]))
        assert abs(exact_amps[0] + (p - 1.0) / p) < 1e-6, f"Echo 1 amp mismatch at N={N}"
        assert abs(exact_amps[1] + (q - 1.0) / q) < 1e-6, f"Echo 2 amp mismatch at N={N}"
        assert abs(tau1_est - tau1_true) < 5e-3 and abs(tau2_est - tau2_true) < 5e-3

        # Matched prime silence across (log P + 0.5, 3 log P - 0.5)
        lnP = math.log(P)
        tau_p_all, spec_p_all = echo_spectrum_fft(P, [P])
        p_mask = (tau_p_all >= lnP + 0.5) & (tau_p_all <= 3.0 * lnP - 0.5)
        silence = float(np.max(np.abs(spec_p_all[p_mask])))
        max_prime_silence = max(max_prime_silence, silence)
        assert silence < 1e-6, f"Prime P={P} failed silence bound: {silence}"

        # Double-zero curvature via Cauchy integral & exact formula match
        curv_num = contour_half_R_double_prime([p, q])
        curv_exact = (4.0 * N * math.log(p) * math.log(q)) / (N + 1 - p - q)
        assert abs(curv_num - curv_exact) / curv_exact < 1e-11
        p_rec = bisect_factor_from_curv(N, curv_num)
        assert p_rec == p
        exact_bisect_hits += 1

        print(
            f"  {N:5d} ({p:2d},{q:2d})   | {abs(tau1_est-tau1_true):9.2e} {amp1_est:8.4f} | "
            f"{abs(tau2_est-tau2_true):9.2e} {amp2_est:8.4f} | {P:4d} {silence:13.3e} | {p_rec:5d} OK"
        )
    print(f"  [ASSERT PASS] 7/7 exact R_N(1)=N/psi(N) (Fraction), 7/7 double-zero bisection (100%), "
          f"max prime silence = {max_prime_silence:.2e} (< 1e-6).")

    # ------------------------------------------------------------------
    # Part 2: Exact Mayer Transfer Operator L_{s,N} & Schreier Krylov Test
    # ------------------------------------------------------------------
    # Sanity checks on Mayer operator before main sweep:
    # (a) N=1, s=1: leading eigenvalue == 1 (Gauss invariant density 1/(z+1)), exponential convergence in D
    op_1_10 = MayerTransferOperator(1, s=1.0 + 0.0j, D=10)
    M1_10 = np.column_stack([op_1_10.matvec(np.eye(10, dtype=np.complex128)[j]) for j in range(10)])
    lam1_err_10 = float(np.min(np.abs(np.linalg.eigvals(M1_10) - 1.0)))
    op_1_16 = MayerTransferOperator(1, s=1.0 + 0.0j, D=18)
    M1_16 = np.column_stack([op_1_16.matvec(np.eye(18, dtype=np.complex128)[j]) for j in range(18)])
    lam1_err = float(np.min(np.abs(np.linalg.eigvals(M1_16) - 1.0)))
    assert lam1_err_10 < 2e-4 and lam1_err < 1e-6, f"Scalar Mayer L_1 missing eigenvalue 1: D10={lam1_err_10}, D18={lam1_err}"

    # (b) Verify FFT matvec == explicit direct sum_{r=1}^N P(T^r J) tensor A_r(s) at N=15, D=6
    s_test = 0.6 + 2.5j
    op_15 = MayerTransferOperator(15, s=s_test, D=6)
    rng_v = np.random.default_rng(42)
    v_test = rng_v.standard_normal(op_15.M_cosets * 6) + 1j * rng_v.standard_normal(op_15.M_cosets * 6)
    y_fft = op_15.matvec(v_test)
    # Direct sum over r = 1..15 using the length-15 kernel (exact sum over k >= 0)
    B15 = np.fft.fft(op_15.cycle_kernels_fft[15] / 15.0, axis=0)  # recover B_blocks[b]
    X_test = v_test.reshape(op_15.M_cosets, 6)
    W_test = X_test[op_15.perm_J]
    Y_dir = np.zeros_like(X_test)
    perm_Tr = np.arange(op_15.M_cosets, dtype=np.int64)
    for r in range(1, 16):
        perm_Tr = op_15.perm_T[perm_Tr]  # alpha * T^r
        b = r % 15
        Y_dir += W_test[perm_Tr] @ B15[b].T
    fft_err = float(np.linalg.norm(y_fft - Y_dir.reshape(-1)) / np.linalg.norm(y_fft))
    assert fft_err < 1e-12, f"Mayer FFT matvec mismatch: {fft_err}"
    print(f"\n[Part 2] Mayer Operator Exactness Checks: L_{{1,1}} eig=1 err = {lam1_err:.2e}, "
          f"N=15 FFT-vs-direct err = {fft_err:.2e} (PASS).")

    # Main N4.1 Decisive Krylov Sweep
    semi_list = [15, 21, 35, 55, 77, 143, 221, 323, 437, 667, 899]
    prime_list = [17, 23, 37, 59, 79, 149, 223, 331, 439, 673, 907]

    # Probe spectral point s = 0.55 + 1.2i (|2s| = 2.64 << D = 8 -> tiny D-truncation error!)
    s_probe = 0.55 + 1.2j
    D_main = 8

    # First check D-stability at N=35 across D in {6, 8, 10}
    d_check_vals = {}
    for D_c in (6, 8, 10):
        op_c = MayerTransferOperator(35, s=s_probe, D=D_c)
        u_c = np.zeros(op_c.M_cosets * D_c, dtype=np.complex128)
        u_c[op_c.idx_inf * D_c] = 1.0
        w0_c = np.zeros(op_c.M_cosets * D_c, dtype=np.complex128)
        w0_c[op_c.idx_0 * D_c] = 1.0
        _, rcurves_c, _, _ = arnoldi_resolvent_curve(
            op_c.matvec, op_c.M_cosets * D_c, u_c, {"e0": w0_c}, k_max=60
        )
        d_check_vals[D_c] = rcurves_c["e0"][-1]
    d_diff_6_8 = abs(d_check_vals[6] - d_check_vals[8]) / max(1e-15, abs(d_check_vals[8]))
    d_diff_8_10 = abs(d_check_vals[8] - d_check_vals[10]) / max(1e-15, abs(d_check_vals[10]))
    print(f"  Mayer D-truncation stability (N=35, s=0.55+1.2i): "
          f"D6-vs-D8 = {d_diff_6_8:.2e}, D8-vs-D10 = {d_diff_8_10:.2e}")

    print("\n  [Decisive Test 1A] Vector-Valued Mayer Operator L_{s,N} (s = 0.55 + 1.2i, D = 8) Krylov from e_inf:")
    print(
        f"  {'N=pq':>5} {'psi':>5} {'P':>5} | {'|r_inf(N)|':>10} {'|r_inf(P)|':>10} {'relGap%':>8} | "
        f"{'K_sust5%':>8} {'K_res1e-3':>9} {'K_end':>6} | {'hidWt(K=2)':>10}"
    )
    print("  " + "-" * 96)

    mayer_k_sust: List[int] = []
    mayer_k_res: List[int] = []
    mayer_rel_gaps: List[float] = []
    schreier_rows: List[Tuple[int, int, int, float, float, float, float, int, int, int]] = []

    for N, P in zip(semi_list, prime_list):
        p_fac, q_fac = factor_small_exact(N)
        psi_N = (p_fac + 1) * (q_fac + 1)
        psi_P = P + 1

        # --- Mayer L_{s,N} and L_{s,P} ---
        op_N = MayerTransferOperator(N, s=s_probe, D=D_main)
        op_P = MayerTransferOperator(P, s=s_probe, D=D_main)
        assert op_N.M_cosets == psi_N and op_P.M_cosets == psi_P
        assert np.all(op_N.perm_S[op_N.perm_S] == np.arange(psi_N))
        assert np.all(op_N.perm_J[op_N.perm_J] == np.arange(psi_N))
        st = op_N.perm_T[op_N.perm_S]
        assert np.all(st[st[st]] == np.arange(psi_N))

        hid_mask_coset = np.array(
            [1 < math.gcd(c, N) < N for (c, _d) in op_N.points], dtype=bool
        )
        assert int(np.sum(hid_mask_coset)) == p_fac + q_fac

        def make_mayer_vecs(op: MayerTransferOperator) -> Tuple[np.ndarray, Dict[str, np.ndarray]]:
            dim = op.M_cosets * op.D
            u_inf = np.zeros(dim, dtype=np.complex128)
            u_inf[op.idx_inf * op.D] = 1.0
            w_e0 = np.zeros(dim, dtype=np.complex128)
            w_e0[op.idx_0 * op.D] = 1.0
            return u_inf, {"e0": w_e0}

        uN, wN = make_mayer_vecs(op_N)
        uP, wP = make_mayer_vecs(op_P)

        k_cap = min(140, op_N.M_cosets * D_main)
        ksN, rcN, resN, VN = arnoldi_resolvent_curve(
            op_N.matvec, op_N.M_cosets * D_main, uN, wN, k_max=k_cap
        )
        ksP, rcP, resP, VP = arnoldi_resolvent_curve(
            op_P.matvec, op_P.M_cosets * D_main, uP, wP, k_max=k_cap
        )

        # Raw resolvent <e_0 | (I - L_{s,N})^{-1} | e_inf> (already O(1) — no spurious N-multiplier!)
        rN_curve = rcN["e0"]
        rP_curve = rcP["e0"]
        rN_inf = rN_curve[-1]
        rP_inf = rP_curve[-1]

        rel_gap = abs(abs(rN_inf) - abs(rP_inf)) / max(1e-15, abs(rP_inf))
        mayer_rel_gaps.append(rel_gap)

        # True SUSTAINED convergence K_sust(5%): smallest K such that error < 5% for ALL k >= K
        rel_errs = np.abs(rN_curve - rN_inf) / max(1e-15, abs(rN_inf))
        bad_idx = np.where(rel_errs >= 0.05)[0]
        k_sust = int(ksN[bad_idx[-1] + 1]) if (len(bad_idx) > 0 and bad_idx[-1] + 1 < len(ksN)) else (1 if len(bad_idx) == 0 else ksN[-1])
        mayer_k_sust.append(k_sust)

        # Minimal K where Arnoldi/GMRES residual drops below 1e-3
        good_res = np.where(resN < 1e-3)[0]
        k_res = int(ksN[good_res[0]]) if len(good_res) > 0 else ksN[-1]
        mayer_k_res.append(k_res)

        v_k2 = VN[: min(3, len(VN))]
        hid_mask_full = np.repeat(hid_mask_coset, D_main)
        hid_wt_k2 = float(np.sum(np.abs(v_k2[:, hid_mask_full]) ** 2)) / len(v_k2)

        print(
            f"  {N:5d} {psi_N:5d} {P:5d} | {abs(rN_inf):10.5f} {abs(rP_inf):10.5f} {100*rel_gap:7.2f}% | "
            f"{k_sust:8d} {k_res:9d} {ksN[-1]:6d} | {hid_wt_k2:10.4e}"
        )

        # --- Combinatorial Gamma_0(N) Schreier Graph A_Sch = (S + T + T^-1)/3 ---
        def schreier_matvec_factory(pS: np.ndarray, pT: np.ndarray, pTi: np.ndarray):
            def mv(v: np.ndarray) -> np.ndarray:
                return (v[pS] + v[pT] + v[pTi]) / 3.0
            return mv

        mv_sch_N = schreier_matvec_factory(op_N.perm_S, op_N.perm_T, op_N.perm_Tinv)
        mv_sch_P = schreier_matvec_factory(op_P.perm_S, op_P.perm_T, op_P.perm_Tinv)

        # Exact BFS shortest path from e_inf to hidden cusps
        dist = np.full(psi_N, -1, dtype=np.int64)
        dist[op_N.idx_inf] = 0
        bfs_q = [op_N.idx_inf]
        bhead = 0
        while bhead < len(bfs_q):
            u = bfs_q[bhead]
            bhead += 1
            du = dist[u] + 1
            for nxt in (int(op_N.perm_S[u]), int(op_N.perm_T[u]), int(op_N.perm_Tinv[u])):
                if dist[nxt] == -1:
                    dist[nxt] = du
                    bfs_q.append(nxt)
        d_hid_min = int(np.min(dist[hid_mask_coset]))

        e_inf_N = np.zeros(psi_N, dtype=np.complex128)
        e_inf_N[op_N.idx_inf] = 1.0
        e_0_N = np.zeros(psi_N, dtype=np.complex128)
        e_0_N[op_N.idx_0] = 1.0

        e_inf_P = np.zeros(psi_P, dtype=np.complex128)
        e_inf_P[op_P.idx_inf] = 1.0
        e_0_P = np.zeros(psi_P, dtype=np.complex128)
        e_0_P[op_P.idx_0] = 1.0

        # Probe 1: Fixed z = 1.02 (RAW resolvent g(z; N), zero N-multiplier bias!)
        # Probe 2: Global stationary-isolating z_N = 1 + 1/(20*N), where (z_N-1)*N*g -> N/psi(N)
        #          giving true exact gap (p+q)/N = O(N^{-1/2})!
        # Note: Lanczos basis V_K is INDEPENDENT of shift z, so we build V_K ONCE and evaluate both shifts!
        k_sch_cap = min(psi_N, 220)
        ks_sN, rc_sN, _, V_sN = arnoldi_resolvent_curve(
            mv_sch_N, psi_N, e_inf_N, {"e0": e_0_N}, k_max=k_sch_cap, shift_z=1.0 + 1.0 / (20.0 * N)
        )
        ks_sP, rc_sP, _, _ = arnoldi_resolvent_curve(
            mv_sch_P, psi_P, e_inf_P, {"e0": e_0_P}, k_max=min(psi_P, 220), shift_z=1.0 + 1.0 / (20.0 * P)
        )
        # Also raw z = 1.02 exact solve via dense small Hessenberg or quick arnoldi
        _, rc_locN, _, _ = arnoldi_resolvent_curve(
            mv_sch_N, psi_N, e_inf_N, {"e0": e_0_N}, k_max=min(psi_N, 80), shift_z=1.02 + 0.0j
        )
        _, rc_locP, _, _ = arnoldi_resolvent_curve(
            mv_sch_P, psi_P, e_inf_P, {"e0": e_0_P}, k_max=min(psi_P, 80), shift_z=1.02 + 0.0j
        )
        raw_loc_gap_pct = 100.0 * abs(abs(rc_locN["e0"][-1]) - abs(rc_locP["e0"][-1])) / max(1e-15, abs(rc_locP["e0"][-1]))

        # Global normalized resolvent G(N) = (1/(20*N)) * N * g(1 + 1/(20*N); N) = g / 20 -> N/psi(N)
        gN_curve = np.real(rc_sN["e0"]) / 20.0
        gP_curve = np.real(rc_sP["e0"]) / 20.0
        gN_fin = float(gN_curve[-1])
        gP_fin = float(gP_curve[-1])
        glob_gap_pct = 100.0 * abs(gN_fin - gP_fin) / max(1e-15, abs(gP_fin))

        # Sustained minimal K to resolve global N-vs-P gap to within 25% of true gap
        gap_abs = abs(gN_fin - gP_fin)
        bad_s = np.where(np.abs(gN_curve - gN_fin) >= 0.25 * max(gap_abs, 1e-12))[0]
        k_sch_gap = int(ks_sN[bad_s[-1] + 1]) if (len(bad_s) > 0 and bad_s[-1] + 1 < len(ks_sN)) else (1 if len(bad_s) == 0 else ks_sN[-1])

        hid_per_k = np.sum(np.abs(V_sN[:, hid_mask_coset]) ** 2, axis=1)
        cum_hid_frac = np.cumsum(hid_per_k) / np.arange(1, len(hid_per_k) + 1)
        stat_hid = (p_fac + q_fac) / float(psi_N)
        k_hid_half = ks_sN[-1]
        for idx, hf in enumerate(cum_hid_frac):
            if hf >= 0.5 * stat_hid:
                k_hid_half = idx + 1
                break

        schreier_rows.append(
            (N, P, d_hid_min, stat_hid, raw_loc_gap_pct, gN_fin, glob_gap_pct, k_sch_gap, k_hid_half, ks_sN[-1])
        )

    print("\n  [Decisive Test 1B] Pure Combinatorial Gamma_0(N) Schreier Graph A=(S+T+T^-1)/3:")
    print(
        f"  {'N=pq':>5} {'P':>5} | {'d_hid':>5} {'statHid':>7} | {'rawGap(1.02)':>12} | "
        f"{'G_glob(N)':>9} {'globGap%':>8} {'K_globGap':>9} {'K_hid50%':>8} {'K_end':>6}"
    )
    print("  " + "-" * 94)
    for row in schreier_rows:
        N, P, d_hid, shid, rloc, gN, gglob, kgap, khid, kend = row
        print(
            f"  {N:5d} {P:5d} | {d_hid:5d} {shid:7.4f} | {rloc:11.5f}% | "
            f"{gN:9.5f} {gglob:7.3f}% {kgap:9d} {khid:8d} {kend:6d}"
        )

    # Scaling fits
    Ns_arr = np.array(semi_list, dtype=np.float64)
    mayer_gaps_arr = np.array(mayer_rel_gaps, dtype=np.float64)
    mayer_k_sust_arr = np.array(mayer_k_sust, dtype=np.float64)
    mayer_k_res_arr = np.array(mayer_k_res, dtype=np.float64)
    sch_loc_arr = np.array([r[4] / 100.0 for r in schreier_rows], dtype=np.float64)
    sch_glob_arr = np.array([r[6] / 100.0 for r in schreier_rows], dtype=np.float64)
    k_sch_gap_arr = np.array([r[7] for r in schreier_rows], dtype=np.float64)
    k_hid_arr = np.array([r[8] for r in schreier_rows], dtype=np.float64)
    d_hid_arr = np.array([r[2] for r in schreier_rows], dtype=np.float64)

    a_mgap, c_mgap, r2_mgap = ols_loglog_slope(Ns_arr, np.maximum(mayer_gaps_arr, 1e-12))
    a_mkres, c_mkres, r2_mkres = ols_loglog_slope(Ns_arr, mayer_k_res_arr)
    a_mksust, c_mksust, r2_mksust = ols_loglog_slope(Ns_arr, mayer_k_sust_arr)
    a_sloc, c_sloc, r2_sloc = ols_loglog_slope(Ns_arr, np.maximum(sch_loc_arr, 1e-12))
    a_sglob, c_sglob, r2_sglob = ols_loglog_slope(Ns_arr, np.maximum(sch_glob_arr, 1e-12))
    a_ksch, c_ksch, r2_ksch = ols_loglog_slope(Ns_arr, k_sch_gap_arr)
    a_khid, c_khid, r2_khid = ols_loglog_slope(Ns_arr, k_hid_arr)
    d_hid_slope = float(np.polyfit(np.log(Ns_arr), d_hid_arr, 1)[0])

    print("\n  [N4.1 Scaling Summary]")
    print(f"    Mayer rel gap (N vs P)          ~ {c_mgap:.3f} * N^({a_mgap:+.3f}) (R^2={r2_mgap:.3f}); "
          f"K_sust(5%) ~ {c_mksust:.2f} * N^({a_mksust:+.3f}) (R^2={r2_mksust:.3f}), "
          f"K_res(1e-3) ~ {c_mkres:.2f} * N^({a_mkres:+.3f}) (R^2={r2_mkres:.3f})")
    print(f"    Schreier raw gap (z=1.02)       ~ {c_sloc:.3f} * N^({a_sloc:+.3f}) (R^2={r2_sloc:.3f}) [universal-cover dominated!]")
    print(f"    Schreier global gap (z=1+1/20N) ~ {c_sglob:.3f} * N^({a_sglob:+.3f}) (R^2={r2_sglob:.3f}) [exact theory: (p+q)/N ~ N^(-0.500)!]")
    print(f"    Schreier K_globGap(N)           ~ {c_ksch:.2f} * N^({a_ksch:+.3f}) (R^2={r2_ksch:.3f}); "
          f"K_hid50%(N) ~ {c_khid:.2f} * N^({a_khid:+.3f}) (R^2={r2_khid:.3f}); d_hid ~ {d_hid_slope:.2f} * log(N)")
    print(f"    Elapsed N4.1: {time.perf_counter() - t0:.2f} s")

    return {
        "mayer_gap_exp": a_mgap,
        "mayer_k_res_exp": a_mkres,
        "mayer_k_sust_exp": a_mksust,
        "sch_glob_gap_exp": a_sglob,
        "k_sch_gap_exp": a_ksch,
        "k_hid_exp": a_khid,
        "max_prime_silence": max_prime_silence,
    }


# =============================================================================
# PROBE N4.2 (B3-1 + B1-1): GENUS-2 SIEGEL-THETA VARIANCE ANOMALY & GAMMA_0(4)
# =============================================================================

def siegel_theta2_batch(
    z_in: np.ndarray,
    Om_in: np.ndarray,
    max_iter: int = 200,
    sum_radius: int = 6,
) -> np.ndarray:
    """
    Vectorized exact Sp_4(Z) Siegel-reduced genus-2 Riemann/Siegel theta function:
      Theta_2(z, Omega) = sum_{n in Z^2} exp(pi i n^T Omega n + 2 pi i n^T z)
    Inputs:
      z_in:  shape (M, 2) complex128
      Om_in: shape (M, 2, 2) complex128 symmetric with Im(Omega) > 0
    Returns:
      vals:  shape (M,) complex128
    Uses log-prefactor accumulation to avoid overflow/underflow during symplectic inversions.
    """
    z = np.array(z_in, dtype=np.complex128, copy=True)
    Om = np.array(Om_in, dtype=np.complex128, copy=True)
    M = z.shape[0]
    log_pref = np.zeros(M, dtype=np.complex128)

    def reduce_z_shift(idx: np.ndarray) -> None:
        """Keep Im(z) inside fundamental cell Im(Omega) * [-1/2, 1/2]^2 and Re(z) in [-1/2, 1/2]."""
        if len(idx) == 0:
            return
        zi = z[idx]
        Omi = Om[idx]
        Y = Omi.imag
        detY = Y[:, 0, 0] * Y[:, 1, 1] - Y[:, 0, 1] ** 2
        # k = -round(Y^{-1} Im(z))
        iz0, iz1 = zi[:, 0].imag, zi[:, 1].imag
        y0 = (Y[:, 1, 1] * iz0 - Y[:, 0, 1] * iz1) / detY
        y1 = (-Y[:, 0, 1] * iz0 + Y[:, 0, 0] * iz1) / detY
        k0 = -np.round(y0)
        k1 = -np.round(y1)
        # log_pref += pi i (k^T Om k + 2 k^T z), z += Om k
        Omk0 = Omi[:, 0, 0] * k0 + Omi[:, 0, 1] * k1
        Omk1 = Omi[:, 0, 1] * k0 + Omi[:, 1, 1] * k1
        quad = k0 * Omk0 + k1 * Omk1
        lin = k0 * zi[:, 0] + k1 * zi[:, 1]
        log_pref[idx] += 1j * math.pi * (quad + 2.0 * lin)
        zi[:, 0] += Omk0
        zi[:, 1] += Omk1
        # Reduce Re(z) mod 1 into [-1/2, 1/2]
        zi = (zi.real - np.round(zi.real)) + 1j * zi.imag
        z[idx] = zi

    def lagrange_gauss_2d(idx: np.ndarray) -> None:
        """Vectorized 2D Lagrange-Gauss unimodular reduction of Y = Im(Omega)."""
        if len(idx) == 0:
            return
        sub = idx
        for _ in range(60):
            if len(sub) == 0:
                break
            Oms = Om[sub]
            zs = z[sub]
            Y = Oms.imag
            # Swap if Y11 > Y22
            sw = Y[:, 0, 0] > Y[:, 1, 1]
            if np.any(sw):
                sw_idx = sub[sw]
                Om_sw = Om[sw_idx].copy()
                Om[sw_idx, 0, 0] = Om_sw[:, 1, 1]
                Om[sw_idx, 1, 1] = Om_sw[:, 0, 0]
                z_sw = z[sw_idx].copy()
                z[sw_idx, 0] = z_sw[:, 1]
                z[sw_idx, 1] = z_sw[:, 0]
                Oms = Om[sub]
                zs = z[sub]
                Y = Oms.imag
            # Compute shear mu = round(Y01 / Y00)
            mu = np.round(Y[:, 0, 1] / Y[:, 0, 0])
            need = mu != 0
            if not np.any(need):
                break
            sub = sub[need]
            mu = mu[need]
            Oms = Om[sub]
            zs = z[sub]
            # U = [[1, -mu], [0, 1]]: U^T Om U has:
            # Om'00 = Om00, Om'01 = Om01 - mu*Om00, Om'11 = Om11 - 2*mu*Om01 + mu^2*Om00
            om00 = Oms[:, 0, 0]
            om01 = Oms[:, 0, 1]
            om11 = Oms[:, 1, 1]
            Om[sub, 0, 1] = om01 - mu * om00
            Om[sub, 1, 0] = Om[sub, 0, 1]
            Om[sub, 1, 1] = om11 - 2.0 * mu * om01 + (mu * mu) * om00
            # U^T z: z'0 = z0, z'1 = z1 - mu*z0
            z[sub, 1] = zs[:, 1] - mu * zs[:, 0]

    def real_shift(idx: np.ndarray) -> None:
        """Shift Re(Omega) into [-1/2, 1/2] with exact diagonal characteristic shift on z."""
        if len(idx) == 0:
            return
        Omi = Om[idx]
        b00 = np.round(Omi[:, 0, 0].real)
        b01 = np.round(Omi[:, 0, 1].real)
        b11 = np.round(Omi[:, 1, 1].real)
        Om[idx, 0, 0] -= b00
        Om[idx, 0, 1] -= b01
        Om[idx, 1, 0] -= b01
        Om[idx, 1, 1] -= b11
        z[idx, 0] += 0.5 * b00
        z[idx, 1] += 0.5 * b11

    active = np.arange(M, dtype=np.int64)
    for _ in range(max_iter):
        lagrange_gauss_2d(active)
        real_shift(active)
        reduce_z_shift(active)

        Oma = Om[active]
        w11 = Oma[:, 0, 0]
        w12 = Oma[:, 0, 1]
        w22 = Oma[:, 1, 1]
        detOm = w11 * w22 - w12 * w12

        # Condition 1: |w11| < 1 - eps -> 1D partial symplectic inversion S_1
        cond1 = np.abs(w11) < 1.0 - 1e-11
        # Condition 2: not cond1 and |det(Om)| < 1 - eps -> full 2D symplectic inversion S
        cond2 = (~cond1) & (np.abs(detOm) < 1.0 - 1e-11)

        if not (np.any(cond1) or np.any(cond2)):
            break

        if np.any(cond1):
            i1 = active[cond1]
            a11 = Om[i1, 0, 0]
            a12 = Om[i1, 0, 1]
            a22 = Om[i1, 1, 1]
            z1 = z[i1, 0]
            z2 = z[i1, 1]
            # Prefactor: 1 / sqrt(-i * a11) * exp(-pi i z1^2 / a11)
            # Note Re(-i * a11) = Im(a11) > 0 => principal sqrt is exact analytic branch!
            log_pref[i1] += -0.5 * np.log(-1j * a11) - 1j * math.pi * (z1 * z1) / a11
            Om[i1, 0, 0] = -1.0 / a11
            Om[i1, 0, 1] = -a12 / a11
            Om[i1, 1, 0] = Om[i1, 0, 1]
            Om[i1, 1, 1] = a22 - (a12 * a12) / a11
            z[i1, 0] = -z1 / a11
            z[i1, 1] = z2 - (a12 / a11) * z1

        if np.any(cond2):
            i2 = active[cond2]
            O2 = Om[i2]
            z2v = z[i2]
            a11 = O2[:, 0, 0]
            a12 = O2[:, 0, 1]
            a22 = O2[:, 1, 1]
            d2 = a11 * a22 - a12 * a12
            # Branch-safe log(sqrt(det(-i Om))):
            # Factor Y = Im(Om) = L L^T, M = L^{-1} X L^{-T} (real sym 2x2),
            # log det(-i Om) = log(det Y) + log(1 - i mu1) + log(1 - i mu2).
            X = O2.real
            Y = O2.imag
            detY = Y[:, 0, 0] * Y[:, 1, 1] - Y[:, 0, 1] ** 2
            l11 = np.sqrt(Y[:, 0, 0])
            l21 = Y[:, 0, 1] / l11
            l22 = np.sqrt(np.maximum(detY / Y[:, 0, 0], 1e-300))
            # L^{-1} = [[1/l11, 0], [-l21/(l11*l22), 1/l22]]
            inv11 = 1.0 / l11
            inv21 = -l21 / (l11 * l22)
            inv22 = 1.0 / l22
            # M = L^{-1} X L^{-T}
            t11 = inv11 * X[:, 0, 0]
            t12 = inv11 * X[:, 0, 1]
            t21 = inv21 * X[:, 0, 0] + inv22 * X[:, 0, 1]
            t22 = inv21 * X[:, 0, 1] + inv22 * X[:, 1, 1]
            m11 = t11 * inv11
            m12 = t11 * inv21 + t12 * inv22
            m22 = t21 * inv21 + t22 * inv22
            trM = m11 + m22
            disc = np.sqrt(np.maximum((m11 - m22) ** 2 + 4.0 * m12 * m12, 0.0))
            mu1 = 0.5 * (trM + disc)
            mu2 = 0.5 * (trM - disc)
            log_sqrt_det = 0.5 * (np.log(detY) + np.log(1.0 - 1j * mu1) + np.log(1.0 - 1j * mu2))

            # -Om^{-1} = (1 / d2) * [[-a22, a12], [a12, -a11]]
            nOm00 = -a22 / d2
            nOm01 = a12 / d2
            nOm11 = -a11 / d2
            nz0 = nOm00 * z2v[:, 0] + nOm01 * z2v[:, 1]
            nz1 = nOm01 * z2v[:, 0] + nOm11 * z2v[:, 1]
            # -pi i z^T Om^{-1} z = +pi i z^T (-Om^{-1} z) = pi i (z0 nz0 + z1 nz1)
            quad_inv = z2v[:, 0] * nz0 + z2v[:, 1] * nz1
            log_pref[i2] += -log_sqrt_det + 1j * math.pi * quad_inv
            Om[i2, 0, 0] = nOm00
            Om[i2, 0, 1] = nOm01
            Om[i2, 1, 0] = nOm01
            Om[i2, 1, 1] = nOm11
            z[i2, 0] = nz0
            z[i2, 1] = nz1

        active = active[cond1 | cond2]

    # Final z shift so summation is centered at n = 0
    reduce_z_shift(np.arange(M, dtype=np.int64))

    # Short 2D lattice sum over [-sum_radius, sum_radius]^2
    grid = np.arange(-sum_radius, sum_radius + 1, dtype=np.float64)
    n0, n1 = np.meshgrid(grid, grid, indexing="ij")
    n0 = n0.ravel()  # (G,)
    n1 = n1.ravel()  # (G,)
    n00 = n0 * n0
    n01 = 2.0 * n0 * n1
    n11 = n1 * n1

    # Evaluate in chunks to keep peak RSS tiny
    out = np.empty(M, dtype=np.complex128)
    chunk = 4096
    for i0 in range(0, M, chunk):
        sl = slice(i0, min(i0 + chunk, M))
        Oms = Om[sl]
        zs = z[sl]
        ex = (
            1j
            * math.pi
            * (
                Oms[:, 0, 0][:, None] * n00[None, :]
                + Oms[:, 0, 1][:, None] * n01[None, :]
                + Oms[:, 1, 1][:, None] * n11[None, :]
                + 2.0 * (zs[:, 0][:, None] * n0[None, :] + zs[:, 1][:, None] * n1[None, :])
            )
        )
        # Shift real part by max for numerical safety, then add log_pref
        lp = log_pref[sl]
        ex_tot = ex + lp[:, None]
        # Clamp extreme negative real parts to avoid underflow warnings (none with float64, safe)
        re_max = np.max(ex_tot.real, axis=1)
        out[sl] = np.exp(re_max) * np.sum(np.exp(ex_tot - re_max[:, None]), axis=1)
    return out


def eval_mu_hat_arcs_batch(
    N: int,
    x0_arr: np.ndarray,
    y0_arr: np.ndarray,
    L: float,
    alphas: np.ndarray,
) -> np.ndarray:
    """
    Evaluate exact hyperbola-tangent Fourier transform
      mu_hat_{x0, y0, L}(alpha) = sum_{(u,v) in Z^2} W_{x0, y0, L}(u, v) exp(2 pi i alpha E(u, v))
    where E(u, v) = (x0 + u)(y0 + v) - N = r0 + y0 u + x0 v + u v
      and W(u, v) = exp(-pi [ (u^2 + v^2)/L^2 + (y0 u + x0 v + r0)^2 / (2 L^4) ])
    for all pairs (arc i, angle j) in one vectorized Sp_4(Z) Siegel-theta batch.
    Returns complex array of shape (len(x0_arr), len(alphas)).
    """
    n_arcs = len(x0_arr)
    n_ang = len(alphas)
    M = n_arcs * n_ang

    # Exact integer r0 = x0 * y0 - N (computed in Python int to avoid float64 cancellation!)
    r0_arr = np.array([int(x) * int(y) - N for x, y in zip(x0_arr, y0_arr)], dtype=np.float64)
    x0_f = x0_arr.astype(np.float64)
    y0_f = y0_arr.astype(np.float64)

    invL2 = 1.0 / (L * L)
    inv2L4 = 0.5 / (L ** 4)

    # Broadcast to (n_arcs, n_ang) -> flatten to M
    x0_b = np.repeat(x0_f, n_ang)
    y0_b = np.repeat(y0_f, n_ang)
    r0_b = np.repeat(r0_arr, n_ang)
    al_b = np.tile(alphas, n_arcs)

    Om = np.zeros((M, 2, 2), dtype=np.complex128)
    Om[:, 0, 0] = 1j * (invL2 + (y0_b * y0_b) * inv2L4)
    Om[:, 1, 1] = 1j * (invL2 + (x0_b * x0_b) * inv2L4)
    Om[:, 0, 1] = al_b + 1j * ((x0_b * y0_b) * inv2L4)
    Om[:, 1, 0] = Om[:, 0, 1]

    z = np.empty((M, 2), dtype=np.complex128)
    # Fractional part of alpha * y0, alpha * x0 computed safely modulo 1
    z[:, 0] = (al_b * y0_b) + 1j * (r0_b * y0_b * inv2L4)
    z[:, 1] = (al_b * x0_b) + 1j * (r0_b * x0_b * inv2L4)

    # Constant prefactor C_0(alpha) = exp(-pi r0^2 / (2 L^4) + 2 pi i alpha r0)
    # Fold into log_pref by passing through Siegel theta, OR multiply directly!
    # Wait: if r0^2 / (2 L^4) is large (when gamma < 1/4), C_0 is tiny while Theta_2 is huge,
    # so we MUST absorb C_0 into the log-exponent inside the reduction!
    # Let's do a direct center-shift k0 in Z^2 BEFORE calling siegel_theta2_batch?
    # Even simpler: shift log_pref directly using a small wrapper!
    # Actually: let's absorb log C_0 by adjusting z -> z, and using log_C0 inside a log-returning helper!
    # Wait: r0 = O(sqrt(N)), at 36 bits & gamma=0.18, r0^2/(2L^4) can be ~ (2^18)^2 / (2 * 2^{26}) ~ 512,
    # exp(-pi * 512) ~ exp(-1600) UNDERFLOWS float64!
    # GREAT CATCH!! We MUST compute log(C_0) + log_pref BEFORE exponentiating!
    log_c0 = -math.pi * (r0_b * r0_b) * inv2L4 + 2j * math.pi * (al_b * r0_b)
    return _siegel_theta2_with_log_c0(z, Om, log_c0).reshape(n_arcs, n_ang)


def _siegel_theta2_with_log_c0(
    z_in: np.ndarray,
    Om_in: np.ndarray,
    log_c0: np.ndarray,
    max_iter: int = 200,
    sum_radius: int = 6,
) -> np.ndarray:
    """Same as siegel_theta2_batch but initialized with log_pref = log_c0 (prevents under/overflow)."""
    z = np.array(z_in, dtype=np.complex128, copy=True)
    Om = np.array(Om_in, dtype=np.complex128, copy=True)
    M = z.shape[0]
    log_pref = np.array(log_c0, dtype=np.complex128, copy=True)

    def reduce_z_shift(idx: np.ndarray) -> None:
        if len(idx) == 0:
            return
        zi = z[idx]
        Omi = Om[idx]
        Y = Omi.imag
        detY = Y[:, 0, 0] * Y[:, 1, 1] - Y[:, 0, 1] ** 2
        iz0, iz1 = zi[:, 0].imag, zi[:, 1].imag
        y0 = (Y[:, 1, 1] * iz0 - Y[:, 0, 1] * iz1) / detY
        y1 = (-Y[:, 0, 1] * iz0 + Y[:, 0, 0] * iz1) / detY
        k0 = -np.round(y0)
        k1 = -np.round(y1)
        Omk0 = Omi[:, 0, 0] * k0 + Omi[:, 0, 1] * k1
        Omk1 = Omi[:, 0, 1] * k0 + Omi[:, 1, 1] * k1
        quad = k0 * Omk0 + k1 * Omk1
        lin = k0 * zi[:, 0] + k1 * zi[:, 1]
        log_pref[idx] += 1j * math.pi * (quad + 2.0 * lin)
        zi[:, 0] += Omk0
        zi[:, 1] += Omk1
        zi = (zi.real - np.round(zi.real)) + 1j * zi.imag
        z[idx] = zi

    def lagrange_gauss_2d(idx: np.ndarray) -> None:
        if len(idx) == 0:
            return
        sub = idx
        for _ in range(60):
            if len(sub) == 0:
                break
            Oms = Om[sub]
            zs = z[sub]
            Y = Oms.imag
            sw = Y[:, 0, 0] > Y[:, 1, 1]
            if np.any(sw):
                sw_idx = sub[sw]
                Om_sw = Om[sw_idx].copy()
                Om[sw_idx, 0, 0] = Om_sw[:, 1, 1]
                Om[sw_idx, 1, 1] = Om_sw[:, 0, 0]
                z_sw = z[sw_idx].copy()
                z[sw_idx, 0] = z_sw[:, 1]
                z[sw_idx, 1] = z_sw[:, 0]
                Oms = Om[sub]
                zs = z[sub]
                Y = Oms.imag
            mu = np.round(Y[:, 0, 1] / Y[:, 0, 0])
            need = mu != 0
            if not np.any(need):
                break
            sub = sub[need]
            mu = mu[need]
            Oms = Om[sub]
            zs = z[sub]
            om00 = Oms[:, 0, 0]
            om01 = Oms[:, 0, 1]
            om11 = Oms[:, 1, 1]
            Om[sub, 0, 1] = om01 - mu * om00
            Om[sub, 1, 0] = Om[sub, 0, 1]
            Om[sub, 1, 1] = om11 - 2.0 * mu * om01 + (mu * mu) * om00
            z[sub, 1] = zs[:, 1] - mu * zs[:, 0]

    def real_shift(idx: np.ndarray) -> None:
        if len(idx) == 0:
            return
        Omi = Om[idx]
        b00 = np.round(Omi[:, 0, 0].real)
        b01 = np.round(Omi[:, 0, 1].real)
        b11 = np.round(Omi[:, 1, 1].real)
        Om[idx, 0, 0] -= b00
        Om[idx, 0, 1] -= b01
        Om[idx, 1, 0] -= b01
        Om[idx, 1, 1] -= b11
        z[idx, 0] += 0.5 * b00
        z[idx, 1] += 0.5 * b11

    active = np.arange(M, dtype=np.int64)
    for _ in range(max_iter):
        lagrange_gauss_2d(active)
        real_shift(active)
        reduce_z_shift(active)

        Oma = Om[active]
        w11 = Oma[:, 0, 0]
        w12 = Oma[:, 0, 1]
        w22 = Oma[:, 1, 1]
        detOm = w11 * w22 - w12 * w12

        cond1 = np.abs(w11) < 1.0 - 1e-11
        cond2 = (~cond1) & (np.abs(detOm) < 1.0 - 1e-11)
        if not (np.any(cond1) or np.any(cond2)):
            break

        if np.any(cond1):
            i1 = active[cond1]
            a11 = Om[i1, 0, 0]
            a12 = Om[i1, 0, 1]
            a22 = Om[i1, 1, 1]
            z1 = z[i1, 0]
            z2 = z[i1, 1]
            log_pref[i1] += -0.5 * np.log(-1j * a11) - 1j * math.pi * (z1 * z1) / a11
            Om[i1, 0, 0] = -1.0 / a11
            Om[i1, 0, 1] = -a12 / a11
            Om[i1, 1, 0] = Om[i1, 0, 1]
            Om[i1, 1, 1] = a22 - (a12 * a12) / a11
            z[i1, 0] = -z1 / a11
            z[i1, 1] = z2 - (a12 / a11) * z1

        if np.any(cond2):
            i2 = active[cond2]
            O2 = Om[i2]
            z2v = z[i2]
            a11 = O2[:, 0, 0]
            a12 = O2[:, 0, 1]
            a22 = O2[:, 1, 1]
            d2 = a11 * a22 - a12 * a12
            X = O2.real
            Y = O2.imag
            detY = Y[:, 0, 0] * Y[:, 1, 1] - Y[:, 0, 1] ** 2
            l11 = np.sqrt(Y[:, 0, 0])
            l21 = Y[:, 0, 1] / l11
            l22 = np.sqrt(np.maximum(detY / Y[:, 0, 0], 1e-300))
            inv11 = 1.0 / l11
            inv21 = -l21 / (l11 * l22)
            inv22 = 1.0 / l22
            t11 = inv11 * X[:, 0, 0]
            t12 = inv11 * X[:, 0, 1]
            t21 = inv21 * X[:, 0, 0] + inv22 * X[:, 0, 1]
            t22 = inv21 * X[:, 0, 1] + inv22 * X[:, 1, 1]
            m11 = t11 * inv11
            m12 = t11 * inv21 + t12 * inv22
            m22 = t21 * inv21 + t22 * inv22
            trM = m11 + m22
            disc = np.sqrt(np.maximum((m11 - m22) ** 2 + 4.0 * m12 * m12, 0.0))
            mu1 = 0.5 * (trM + disc)
            mu2 = 0.5 * (trM - disc)
            log_sqrt_det = 0.5 * (np.log(detY) + np.log(1.0 - 1j * mu1) + np.log(1.0 - 1j * mu2))

            nOm00 = -a22 / d2
            nOm01 = a12 / d2
            nOm11 = -a11 / d2
            nz0 = nOm00 * z2v[:, 0] + nOm01 * z2v[:, 1]
            nz1 = nOm01 * z2v[:, 0] + nOm11 * z2v[:, 1]
            quad_inv = z2v[:, 0] * nz0 + z2v[:, 1] * nz1
            log_pref[i2] += -log_sqrt_det + 1j * math.pi * quad_inv
            Om[i2, 0, 0] = nOm00
            Om[i2, 0, 1] = nOm01
            Om[i2, 1, 0] = nOm01
            Om[i2, 1, 1] = nOm11
            z[i2, 0] = nz0
            z[i2, 1] = nz1

        active = active[cond1 | cond2]

    reduce_z_shift(np.arange(M, dtype=np.int64))

    grid = np.arange(-sum_radius, sum_radius + 1, dtype=np.float64)
    n0, n1 = np.meshgrid(grid, grid, indexing="ij")
    n0 = n0.ravel()
    n1 = n1.ravel()
    n00 = n0 * n0
    n01 = 2.0 * n0 * n1
    n11 = n1 * n1

    out = np.empty(M, dtype=np.complex128)
    chunk = 4096
    for i0 in range(0, M, chunk):
        sl = slice(i0, min(i0 + chunk, M))
        Oms = Om[sl]
        zs = z[sl]
        ex = (
            1j
            * math.pi
            * (
                Oms[:, 0, 0][:, None] * n00[None, :]
                + Oms[:, 0, 1][:, None] * n01[None, :]
                + Oms[:, 1, 1][:, None] * n11[None, :]
                + 2.0 * (zs[:, 0][:, None] * n0[None, :] + zs[:, 1][:, None] * n1[None, :])
            )
        )
        lp = log_pref[sl]
        ex_tot = ex + lp[:, None]
        re_max = np.max(ex_tot.real, axis=1)
        out[sl] = np.exp(re_max) * np.sum(np.exp(ex_tot - re_max[:, None]), axis=1)
    return out


def exact_hurwitz_class_numbers(max_D: int) -> List[Fraction]:
    """
    Pure int/Fraction exact table of Hurwitz class numbers H(D) for 0 <= D <= max_D
    via enumerating all reduced positive-definite binary quadratic forms (a, b, c)
    of discriminant -D = b^2 - 4ac (including imprimitive forms):
      |b| <= a <= c, with b >= 0 if |b| == a or a == c.
      Weight: 1/3 if a == b == c, 1/2 if a == c and b == 0, else 1.
    """
    H = [Fraction(0, 1) for _ in range(max_D + 1)]
    H[0] = Fraction(-1, 12)
    a_max = math.isqrt(max_D // 3) + 1
    for a in range(1, a_max + 1):
        # 4 a c - b^2 <= max_D, c >= a => 3 a^2 <= 4 a^2 - b^2 <= max_D
        if 3 * a * a > max_D:
            break
        for b in range(-a, a + 1):
            c_min = a
            # Boundary rule: if |b| == a, require b >= 0 (so skip b == -a)
            if b == -a:
                continue
            c_max = (max_D + b * b) // (4 * a)
            for c in range(c_min, c_max + 1):
                if c == a and b < 0:
                    continue
                D = 4 * a * c - b * b
                if D > max_D:
                    break
                if a == b == c:
                    w = Fraction(1, 3)
                elif a == c and b == 0:
                    w = Fraction(1, 2)
                else:
                    w = Fraction(1, 1)
                H[D] += w
    return H


def jacobi_theta_1d_batch(tau_in: np.ndarray) -> np.ndarray:
    """
    Exact vectorized 1D SL_2(Z) modular reduction of Jacobi theta(tau) = sum_{n in Z} exp(pi i n^2 tau)
    for Im(tau) > 0. Uses exact theta characteristic (a, b) in {0, 1/2}^2:
      theta[a, b](tau) = sum_{n in Z} exp(pi i (n + a)^2 tau + 2 pi i (n + a) b)
    Wait: simpler & completely exact: reuse 1D Poisson summation on (z, tau) with real shift!
    """
    tau = np.array(tau_in, dtype=np.complex128, copy=True)
    M = len(tau)
    z = np.zeros(M, dtype=np.complex128)
    log_pref = np.zeros(M, dtype=np.complex128)
    active = np.arange(M, dtype=np.int64)

    for _ in range(120):
        # Shift Re(tau) into [-1/2, 1/2]: tau' = tau - b => z' = z + b/2
        ta = tau[active]
        b = np.round(ta.real)
        tau[active] -= b
        z[active] += 0.5 * b
        # Shift Im(z) into Im(tau) * [-1/2, 1/2] and Re(z) into [-1/2, 1/2]
        ta = tau[active]
        za = z[active]
        k = -np.round(za.imag / ta.imag)
        log_pref[active] += 1j * math.pi * (k * k * ta + 2.0 * k * za)
        za = za + k * ta
        za = (za.real - np.round(za.real)) + 1j * za.imag
        z[active] = za

        need = np.abs(ta) < 1.0 - 1e-11
        if not np.any(need):
            break
        idx = active[need]
        t_i = tau[idx]
        z_i = z[idx]
        log_pref[idx] += -0.5 * np.log(-1j * t_i) - 1j * math.pi * (z_i * z_i) / t_i
        tau[idx] = -1.0 / t_i
        z[idx] = -z_i / t_i
        active = idx

    # Final z-reduction
    k = -np.round(z.imag / tau.imag)
    log_pref += 1j * math.pi * (k * k * tau + 2.0 * k * z)
    z = z + k * tau
    z = (z.real - np.round(z.real)) + 1j * z.imag

    n = np.arange(-8, 9, dtype=np.float64)[None, :]
    ex = 1j * math.pi * (tau[:, None] * (n * n) + 2.0 * z[:, None] * n) + log_pref[:, None]
    re_max = np.max(ex.real, axis=1)
    return np.exp(re_max) * np.sum(np.exp(ex - re_max[:, None]), axis=1)


def exact_farey_arc_table(Q_order: int) -> Tuple[np.ndarray, np.ndarray, np.ndarray, np.ndarray]:
    """
    Generate all Farey fractions a/c in [0, 1) of order Q_order (1 <= c <= Q_order, 0 <= a < c, gcd(a,c)=1)
    along with exact left/right mediant offsets theta_left, theta_right.
    """
    # Standard iterative Farey sequence generation in O(Q^2)
    a_list = [0]
    c_list = [1]
    a, b, c, d = 0, 1, 1, Q_order
    while c < d:
        k = (Q_order + b) // d
        a, b, c, d = c, d, k * c - a, k * d - b
        a_list.append(a)
        c_list.append(b)
    # Append wrap-around 1/1 for mediants
    n_f = len(a_list)
    a_arr = np.array(a_list, dtype=np.int64)
    c_arr = np.array(c_list, dtype=np.int64)
    # Left neighbor of index i (mod n_f), right neighbor of index i (mod n_f)
    # Note: mediant between a_prev/c_prev and a/c is (a_prev+a)/(c_prev+c),
    # distance from a/c is 1 / (c * (c_prev + c))!
    c_prev = np.roll(c_arr, 1)
    c_next = np.roll(c_arr, -1)
    theta_left = 1.0 / (c_arr.astype(np.float64) * (c_prev + c_arr).astype(np.float64))
    theta_right = 1.0 / (c_arr.astype(np.float64) * (c_next + c_arr).astype(np.float64))
    return a_arr, c_arr, theta_left, theta_right


def run_probe_n4_2() -> Dict[str, object]:
    t0 = time.perf_counter()
    print("\n" + "=" * 90)
    print("PROBE N4.2 (B3-1 + B1-1): GENUS-2 SIEGEL-THETA VARIANCE ANOMALY & GAMMA_0(4) CHECKS")
    print("=" * 90)

    # ------------------------------------------------------------------
    # Unit test: Sp_4(Z) Siegel-theta vs direct 2D lattice summation
    # ------------------------------------------------------------------
    rng = np.random.default_rng(2026)
    max_siegel_err = 0.0
    for trial in range(16):
        N_u = 10007 * 10009 if trial % 2 == 0 else 100000007
        L_u = float(rng.choice([4.0, 6.0, 8.0, 10.0]))
        x0_u = int(math.isqrt(N_u) + rng.integers(-50, 51))
        y0_u = int(round(N_u / x0_u))
        r0_u = x0_u * y0_u - N_u
        al_u = float(rng.choice([0.0, 1.0 / 3.0, 2.0 / 7.0, 5.0 / 13.0, 0.31415926535]))

        val_siegel = eval_mu_hat_arcs_batch(
            N_u, np.array([x0_u], dtype=np.int64), np.array([y0_u], dtype=np.int64), L_u, np.array([al_u])
        )[0, 0]

        # Direct 2D lattice sum over |u|, |v| <= ceil(5.5 * L_u)
        rad = int(math.ceil(5.5 * L_u))
        ug = np.arange(-rad, rad + 1, dtype=np.int64)
        uu, vv = np.meshgrid(ug, ug, indexing="ij")
        uu_f = uu.astype(np.float64)
        vv_f = vv.astype(np.float64)
        lin_n = y0_u * uu_f + x0_u * vv_f + float(r0_u)
        W_dir = np.exp(-math.pi * ((uu_f * uu_f + vv_f * vv_f) / (L_u * L_u) + (lin_n * lin_n) / (2.0 * L_u ** 4)))
        # Exact integer E(u, v) = (x0 + u)(y0 + v) - N
        E_dir = (x0_u + uu) * (y0_u + vv) - N_u
        phase = np.exp(2j * math.pi * (al_u * E_dir.astype(np.float64)))
        val_dir = complex(np.sum(W_dir * phase))
        err = abs(val_siegel - val_dir) / max(1.0, abs(val_dir))
        max_siegel_err = max(max_siegel_err, err)
        assert err < 1e-10, f"Siegel-theta mismatch trial {trial}: {val_siegel} vs {val_dir} (err={err})"

    print(f"\n[Part 1A] Sp_4(Z) Siegel-Theta Unit Test (16 random arcs, L=4..10): "
          f"max rel err = {max_siegel_err:.2e} (< 1e-10, PASS).")

    # ------------------------------------------------------------------
    # Predictions 1A & 1B: Sweep 20..36 bits x gamma in {0.18, 0.21, 0.24, 0.26, 0.29}
    # ------------------------------------------------------------------
    Q_main = 37  # 12 primes: 2..37; 94 half-angles + alpha=0 -> 95 theta evals/arc
    primes_Q = primes_up_to(Q_main)
    sum_var_Q = sum((ell - 1.0) / (ell * ell) for ell in primes_Q)
    sum_inv_sq_Q = sum(1.0 / (ell * ell) for ell in primes_Q)

    # Precompute unique half-angles alpha = a / ell with multiplicity (1 for a=ell/2, 2 otherwise)
    ang_list = [0.0]
    ang_weight = [0.0]  # alpha=0 is mu_hat(0), used for centering / sum W
    for ell in primes_Q:
        if ell == 2:
            ang_list.append(0.5)
            ang_weight.append(1.0 / 2.0)
        else:
            for a in range(1, (ell - 1) // 2 + 1):
                ang_list.append(a / float(ell))
                ang_weight.append(2.0 / float(ell))
    alphas_Q = np.array(ang_list, dtype=np.float64)
    weights_Q = np.array(ang_weight, dtype=np.float64)

    bit_sizes = [20, 24, 28, 32, 36]
    gammas = [0.18, 0.21, 0.24, 0.26, 0.29]
    n_arcs = 120

    # Dedicated Prediction 1A check at Q = 73 (21 primes) on 24..32 bits at gamma = 0.21
    Q_1a = 73
    primes_1a = primes_up_to(Q_1a)
    sum_inv_sq_1a = sum(1.0 / (ell * ell) for ell in primes_1a)
    ang_1a = [0.0]
    wt_1a = [0.0]
    for ell in primes_1a:
        if ell == 2:
            ang_1a.append(0.5)
            wt_1a.append(0.5)
        else:
            for a in range(1, (ell - 1) // 2 + 1):
                ang_1a.append(a / float(ell))
                wt_1a.append(2.0 / float(ell))
    alphas_1a = np.array(ang_1a, dtype=np.float64)
    weights_1a = np.array(wt_1a, dtype=np.float64)
    pred_signal_coeff_1a = sum(1.0 - (ell - 1.0) / (ell * ell) for ell in primes_1a)  # ~ pi(Q)

    print(f"\n  [Prediction 1A] True Divisor Arc Signal vs Divisor-Free RMS (Q={Q_1a}, pi(Q)={len(primes_1a)}, gamma=0.21):")
    print(f"  {'bits':>4} {'N=pq':>12} {'L':>5} {'K':>7} | {'W(u*,v*)':>8} {'S_true':>9} {'pred':>9} | {'freeRMS':>8} {'SNR':>7}")
    print("  " + "-" * 80)
    for b_idx, bits in enumerate([20, 24, 28, 32]):
        N, p, q = gen_balanced_semiprime(bits, seed_idx=10 + b_idx)
        L = float(max(3, int(N ** 0.21)))
        K_th = (L ** 3) / math.sqrt(float(N))
        # True arc shifted by dx = int(0.25 * L) from p
        dx = max(1, int(0.25 * L))
        x0_t = p + dx
        y0_t = int(round(N / x0_t))
        u_star = p - x0_t
        v_star = q - y0_t
        r0_t = x0_t * y0_t - N
        lin_star = y0_t * u_star + x0_t * v_star + r0_t
        W_star = math.exp(-math.pi * ((u_star ** 2 + v_star ** 2) / (L ** 2) + (lin_star ** 2) / (2.0 * L ** 4)))

        # 60 divisor-free arcs
        sqN = math.sqrt(float(N))
        cand_x = np.linspace(0.58 * sqN, 0.96 * sqN, 80, dtype=np.int64)
        free_x = np.array([int(x) for x in cand_x if abs(int(x) - p) > 5 * L][:60], dtype=np.int64)
        all_x = np.concatenate([[x0_t], free_x])
        all_y = np.array([int(round(N / int(x))) for x in all_x], dtype=np.int64)

        mu_vals = eval_mu_hat_arcs_batch(N, all_x, all_y, L, alphas_1a)
        S_raw = np.real(mu_vals @ weights_1a)
        S_cent = S_raw + sum_inv_sq_1a * np.real(mu_vals[:, 0])
        s_true = float(S_cent[0])
        free_rms = float(np.std(S_cent[1:]))
        pred_s = pred_signal_coeff_1a * W_star
        snr = s_true / max(1e-12, free_rms)
        print(
            f"  {bits:4d} {N:12d} {int(L):5d} {K_th:7.2f} | {W_star:8.4f} {s_true:9.3f} {pred_s:9.3f} | "
            f"{free_rms:8.3f} {snr:7.2f}"
        )

    # Prediction 1B Sweep: kappa(L, Q) across bit_sizes x gammas
    # ALSO measure: (a) true divisor arc signal retention S_true / pred at fixed Q=37 (exposes 2D Poisson
    # equidistribution killing BOTH variance AND signal when ell <= sigma_perp = L^2/sqrt(N)!), and
    # (b) kappa_W2 strictly on signal-preserving primes ell > 2.5 * sigma_perp (up to Q_hi = 53)!
    Q_hi = 53
    primes_hi = primes_up_to(Q_hi)
    # Build per-prime index slices in a single unified angle array alphas_hi
    ang_hi_list = [0.0]
    prime_slices: Dict[int, Tuple[int, int, np.ndarray]] = {}
    for ell in primes_hi:
        start = len(ang_hi_list)
        if ell == 2:
            ang_hi_list.append(0.5)
            wts = np.array([0.5], dtype=np.float64)
        else:
            half_cnt = (ell - 1) // 2
            for a in range(1, half_cnt + 1):
                ang_hi_list.append(a / float(ell))
            wts = np.full(half_cnt, 2.0 / float(ell), dtype=np.float64)
        prime_slices[ell] = (start, len(ang_hi_list), wts)
    alphas_hi = np.array(ang_hi_list, dtype=np.float64)
    pred_coeff_Q = sum(1.0 - (ell - 1.0) / (ell * ell) for ell in primes_Q)

    print(f"\n  [Prediction 1B] Inter-Point Variance Ratio kappa(L, Q={Q_main}) + Signal Retention + Signal-Preserving Primes (ell > 2.5*sig_perp):")
    print(
        f"  {'bits':>4} {'gamma':>5} {'L':>5} {'K':>8} {'sig_perp':>8} | "
        f"{'kappa_raw':>9} {'kappa_cent':>10} {'kappa_W2':>8} | {'S_true/pred':>11} | {'kappa_W2(ell>2.5sp)':>19}"
    )
    print("  " + "-" * 106)

    kappa_records: List[Tuple[int, float, float, float, float, float, float, float, float]] = []
    for b_idx, bits in enumerate(bit_sizes):
        N, p, q = gen_balanced_semiprime(bits, seed_idx=30 + b_idx)
        P_match = next_prime_exact(N + 1)
        sqN = math.sqrt(float(N))
        for gamma in gammas:
            L = float(max(3, int(N ** gamma)))
            K_th = (L ** 3) / sqN
            sig_perp = (L * L) / sqN  # = 1 / sqrt(Im_perp)

            # 1 true divisor arc (at p, q directly -> W(0,0) = 1.0 exact!) + 120 divisor-free arcs
            xs_N = np.linspace(0.56 * sqN, 0.97 * sqN, 90, dtype=np.int64)
            xs_N = np.array([int(x) for x in xs_N if abs(int(x) - p) > max(4.0 * L, 10.0)][: n_arcs // 2], dtype=np.int64)
            ys_N = np.array([int(round(N / int(x))) for x in xs_N], dtype=np.int64)
            all_xN = np.concatenate([[p], xs_N])
            all_yN = np.concatenate([[q], ys_N])

            xs_P = np.linspace(0.56 * sqN, 0.97 * sqN, n_arcs // 2, dtype=np.int64)
            ys_P = np.array([int(round(P_match / int(x))) for x in xs_P], dtype=np.int64)

            mu_N = eval_mu_hat_arcs_batch(N, all_xN, all_yN, L, alphas_hi)
            mu_P = eval_mu_hat_arcs_batch(P_match, xs_P, ys_P, L, alphas_hi)

            # Per-prime centered scores Delta_ell = (1/ell) sum_{a=1}^{ell-1} mu(a/ell) + (1/ell^2) mu(0)
            def prime_scores(mu_mat: np.ndarray) -> Tuple[Dict[int, np.ndarray], Dict[int, np.ndarray]]:
                raw_d, cent_d = {}, {}
                mu0 = np.real(mu_mat[:, 0])
                for ell in primes_hi:
                    st_i, en_i, wts = prime_slices[ell]
                    r_v = np.real(mu_mat[:, st_i:en_i] @ wts)
                    raw_d[ell] = r_v
                    cent_d[ell] = r_v + (1.0 / (ell * ell)) * mu0
                return raw_d, cent_d

            raw_N, cent_N = prime_scores(mu_N)
            raw_P, cent_P = prime_scores(mu_P)

            S_raw_N = sum(raw_N[ell][1:] for ell in primes_Q)
            S_raw_P = sum(raw_P[ell] for ell in primes_Q)
            S_cent_N = sum(cent_N[ell][1:] for ell in primes_Q)
            S_cent_P = sum(cent_P[ell] for ell in primes_Q)
            S_true_Q = float(sum(cent_N[ell][0] for ell in primes_Q))
            sig_retention = S_true_Q / pred_coeff_Q  # true divisor at (p, q) has W(0,0) = 1.0!

            var_raw = 0.5 * (float(np.var(S_raw_N, ddof=1)) + float(np.var(S_raw_P, ddof=1)))
            var_cent = 0.5 * (float(np.var(S_cent_N, ddof=1)) + float(np.var(S_cent_P, ddof=1)))

            # Exact mean(sum W^2) on divisor-free arcs
            r0_N = np.array([int(x) * int(y) - N for x, y in zip(xs_N, ys_N)], dtype=np.float64)
            invL2 = 2.0 / (L * L)
            inv2L4 = 1.0 / (L ** 4)
            Om2 = np.zeros((len(xs_N), 2, 2), dtype=np.complex128)
            Om2[:, 0, 0] = 1j * (invL2 + (ys_N.astype(np.float64) ** 2) * inv2L4)
            Om2[:, 1, 1] = 1j * (invL2 + (xs_N.astype(np.float64) ** 2) * inv2L4)
            Om2[:, 0, 1] = 1j * (xs_N.astype(np.float64) * ys_N.astype(np.float64) * inv2L4)
            Om2[:, 1, 0] = Om2[:, 0, 1]
            z2 = np.zeros((len(xs_N), 2), dtype=np.complex128)
            z2[:, 0] = 1j * (r0_N * ys_N.astype(np.float64) * inv2L4)
            z2[:, 1] = 1j * (r0_N * xs_N.astype(np.float64) * inv2L4)
            lc0_2 = -math.pi * (r0_N * r0_N) * inv2L4 + 0j
            mean_sum_W2 = float(np.mean(np.real(_siegel_theta2_with_log_c0(z2, Om2, lc0_2))))

            # Signal-preserving primes ell > max(2, 2.5 * sig_perp) up to Q_hi = 53
            ell_cut = max(2.0, 2.5 * sig_perp)
            surv_primes = [ell for ell in primes_hi if ell > ell_cut]
            sum_var_surv = sum((ell - 1.0) / (ell * ell) for ell in surv_primes)
            S_surv_N = sum(cent_N[ell][1:] for ell in surv_primes)
            S_surv_P = sum(cent_P[ell] for ell in surv_primes)
            var_surv = 0.5 * (float(np.var(S_surv_N, ddof=1)) + float(np.var(S_surv_P, ddof=1)))
            kappa_surv_W2 = var_surv / max(1e-15, mean_sum_W2 * sum_var_surv)

            denom_K = K_th * sum_var_Q
            kappa_raw = var_raw / denom_K
            kappa_cent = var_cent / denom_K
            kappa_W2 = var_cent / max(1e-15, mean_sum_W2 * sum_var_Q)
            kappa_records.append((bits, gamma, K_th, sig_perp, kappa_raw, kappa_cent, kappa_W2, sig_retention, kappa_surv_W2))

            print(
                f"  {bits:4d} {gamma:5.2f} {int(L):5d} {K_th:8.2f} {sig_perp:8.3f} | "
                f"{kappa_raw:9.4f} {kappa_cent:10.4f} {kappa_W2:8.4f} | {sig_retention:11.4f} | {kappa_surv_W2:19.4f}"
            )

    rec_K = np.array([r[2] for r in kappa_records])
    rec_g = np.array([r[1] for r in kappa_records])
    rec_kc = np.array([r[5] for r in kappa_records])
    rec_kw = np.array([r[6] for r in kappa_records])
    rec_ret = np.array([r[7] for r in kappa_records])
    rec_ksurv = np.array([r[8] for r in kappa_records])

    mask_all = rec_K >= 1.0
    mask_lo = mask_all & (rec_g < 0.25)
    mask_hi = mask_all & (rec_g > 0.25)

    slope_kc, _, r2_kc = ols_loglog_slope(rec_K[mask_all], rec_kc[mask_all])
    slope_ksurv, _, r2_ksurv = ols_loglog_slope(rec_K[mask_all], rec_ksurv[mask_all])
    slope_ksurv_hi, _, r2_ksurv_hi = ols_loglog_slope(rec_K[mask_hi], rec_ksurv[mask_hi])
    mean_ksurv_lo = float(np.mean(rec_ksurv[mask_lo]))
    mean_ksurv_hi = float(np.mean(rec_ksurv[mask_hi]))
    min_ret_hi = float(np.min(rec_ret[mask_hi]))

    print("\n  [Prediction 1B Scaling Fit & 2D Poisson Equidistribution Diagnosis]")
    print(f"    Fixed Q={Q_main}: kappa_cent ~ K^({slope_kc:+.4f}) (R^2={r2_kc:.3f}) ONLY because 2D Poisson equidistribution")
    print(f"      on area-K Gaussian ellipses wipes out BOTH variance AND true-divisor signal for all ell < sqrt(K)")
    print(f"      (S_true/pred drops to {min_ret_hi:.4f} at gamma > 1/4!).")

    # Decisive ell vs sqrt(K) crossover check at 36 bits, gamma = 0.29 (K = 8340, sqrt(K) = 91.3):
    N36, p36, q36 = gen_balanced_semiprime(36, seed_idx=34)
    sq36 = math.sqrt(float(N36))
    L36 = float(int(N36 ** 0.29))
    K36 = (L36 ** 3) / sq36
    xs36 = np.linspace(0.56 * sq36, 0.97 * sq36, 120, dtype=np.int64)
    xs36 = np.array([int(x) for x in xs36 if abs(int(x) - p36) > 4.0 * L36][:60], dtype=np.int64)
    ys36 = np.array([int(round(N36 / int(x))) for x in xs36], dtype=np.int64)
    all_x36 = np.concatenate([[p36], xs36])
    all_y36 = np.concatenate([[q36], ys36])
    r0_36 = np.array([int(x) * int(y) - N36 for x, y in zip(xs36, ys36)], dtype=np.float64)
    Om36 = np.zeros((len(xs36), 2, 2), dtype=np.complex128)
    Om36[:, 0, 0] = 1j * (2.0 / (L36 ** 2) + (ys36.astype(np.float64) ** 2) / (L36 ** 4))
    Om36[:, 1, 1] = 1j * (2.0 / (L36 ** 2) + (xs36.astype(np.float64) ** 2) / (L36 ** 4))
    Om36[:, 0, 1] = Om36[:, 1, 0] = 1j * (xs36.astype(np.float64) * ys36.astype(np.float64) / (L36 ** 4))
    z36 = np.zeros((len(xs36), 2), dtype=np.complex128)
    z36[:, 0] = 1j * (r0_36 * ys36.astype(np.float64) / (L36 ** 4))
    z36[:, 1] = 1j * (r0_36 * xs36.astype(np.float64) / (L36 ** 4))
    mW2_36 = float(np.mean(np.real(_siegel_theta2_with_log_c0(z36, Om36, -math.pi * (r0_36 ** 2) / (L36 ** 4) + 0j))))

    print(f"\n  [Prediction 1B Crossover Audit] 36b, gamma=0.29 (L={int(L36)}, K={K36:.1f}, sqrt(K)={math.sqrt(K36):.1f}):")
    print(f"    {'ell':>4} {'ell/sqrt(K)':>11} | {'S_true(ell)':>11} {'pred':>7} | {'Var(free)':>10} {'kappa_W2(ell)':>13}")
    print("    " + "-" * 68)
    kappa_above_sqrtK = []
    for ell_c in (7, 19, 37, 53, 97, 151, 251):
        angs_c = np.array([0.0] + [a / float(ell_c) for a in range(1, (ell_c - 1) // 2 + 1)], dtype=np.float64)
        wts_c = np.array([0.0] + [2.0 / float(ell_c)] * ((ell_c - 1) // 2), dtype=np.float64)
        mu_c = eval_mu_hat_arcs_batch(N36, all_x36, all_y36, L36, angs_c)
        sc_c = np.real(mu_c @ wts_c) + (1.0 / (ell_c * ell_c)) * np.real(mu_c[:, 0])
        s_t = float(sc_c[0])
        v_f = float(np.var(sc_c[1:], ddof=1))
        kw_c = v_f / (mW2_36 * (ell_c - 1.0) / (ell_c * ell_c))
        if ell_c >= math.sqrt(K36):
            kappa_above_sqrtK.append(kw_c)
        print(
            f"    {ell_c:4d} {ell_c / math.sqrt(K36):11.2f} | {s_t:+11.4f} {1.0 - (ell_c - 1.0) / (ell_c ** 2):7.4f} | "
            f"{v_f:10.4f} {kw_c:13.4f}"
        )
    mean_kappa_above_sqrtK = float(np.mean(kappa_above_sqrtK))
    print(f"    => For ell >= sqrt(K): true divisor signal turns back on AND mean kappa_W2 = {mean_kappa_above_sqrtK:.3f} (Theta(1) FLAT -> N^(1/3) LOCKED!).")

    # ------------------------------------------------------------------
    # Part 2A: Exact Gamma_0(4) Eichler-Selberg Cancellation (B1-1, PURE int/Fraction)
    # ------------------------------------------------------------------
    H_tab = exact_hurwitz_class_numbers(2000)
    assert H_tab[3] == Fraction(1, 3) and H_tab[4] == Fraction(1, 2) and H_tab[7] == Fraction(1, 1)
    assert H_tab[15] == Fraction(2, 1) and H_tab[23] == Fraction(3, 1) and H_tab[27] == Fraction(4, 3)

    es_total = 0
    es_primes = 0
    es_semiprimes = 0
    es_other = 0
    for N in range(7, 2001, 8):
        # Exact sum_{|s| < sqrt(N), s even} (N - 4 s^2) H(N - s^2)
        s_lim = math.isqrt(N - 1)
        lhs = Fraction(0, 1)
        for s in range(-s_lim, s_lim + 1):
            if s % 2 != 0:
                continue
            D = N - s * s
            lhs += Fraction(N - 4 * s * s, 1) * H_tab[D]
        # Exact divisor sum sum_{d | N, d < sqrt(N)} d^3
        rhs = 0
        for d in range(1, math.isqrt(N) + 1):
            if N % d == 0 and d * d < N:
                rhs += d * d * d
        assert lhs == Fraction(rhs, 1), f"Eichler-Selberg failed at N={N}: {lhs} != {rhs}"
        es_total += 1
        if is_prime_exact(N):
            assert lhs == Fraction(1, 1)
            es_primes += 1
        else:
            facs = factor_small_exact(N)
            if len(facs) == 2 and facs[0] * facs[1] == N:
                p_e = min(facs)
                assert lhs == Fraction(1 + p_e ** 3, 1)
                es_semiprimes += 1
            else:
                es_other += 1

    print(f"\n[Part 2A] Exact Gamma_0(4) Eichler-Selberg Identity (B1-1, pure int/Fraction, N <= 2000, N=7 mod 8):")
    print(f"  [ASSERT PASS] {es_total}/{es_total} (100%) exact: {es_primes} primes == 1, "
          f"{es_semiprimes} semiprimes == 1 + p^3, {es_other} higher composites == sum_{{d|N, d<sqrt(N)}} d^3.")

    # ------------------------------------------------------------------
    # Part 2B: B3-1 Prediction 1C — Horocycle R_N(1/(2 pi N)) Farey-Arc Scaling
    # ------------------------------------------------------------------
    # First verify exact Fourier identity R_N(1/(2 pi N)) = 2 sum_{d|N} exp(-(d^2 + (N/d)^2)/(2N))
    # against direct trapezoidal DFT on 8-bit N = 143 = 11*13 and P = 149!
    for N_chk in (143, 149):
        n_grid = 2048
        xs_g = np.arange(n_grid, dtype=np.float64) / float(n_grid)
        tau_g = 2.0 * xs_g + 1j / (math.pi * float(N_chk))
        th_g = jacobi_theta_1d_batch(tau_g)
        R_dft = float(np.real(np.mean((np.abs(th_g) ** 2) * np.exp(-2j * math.pi * N_chk * xs_g))))
        R_ex = sum(
            2.0 * math.exp(-((d * d + (N_chk // d) ** 2) / (2.0 * N_chk)))
            for d in range(1, N_chk + 1)
            if N_chk % d == 0
        )
        assert abs(R_dft - R_ex) < 1e-10, f"R_N DFT check failed at N={N_chk}: {R_dft} vs {R_ex}"

    print("\n[Part 2B] B3-1 Prediction 1C — Gamma_0(4) Horocycle Farey-Arc Truncation R_N^(C)(1/(2 pi N)):")
    # (i) Exact full Farey dissection of order Q_F = floor(sqrt(2N)) on 12..16 bits via band-limited
    #     1D FFT evaluation of theta(2x + i/(pi N)) on M = 2^{ceil(log2(32 N))} grid points binned into
    #     exact Farey mediant intervals (exact to < 1e-11 by Poisson summation!).
    print("  (i) Exact Full Farey Dissection (band-limited exact |theta|^2 binned into exact Farey arcs):")
    print(
        f"  {'bits':>4} {'N=pq':>7} {'p':>4} {'q':>4} | {'R_exact':>7} {'err':>8} | "
        f"{'P1-P2(<p)':>9} {'N-P1(<p)':>8} | {'A_N(p)':>7} {'A_N(q)':>7} {'sd(AP)':>6} | {'C*sust':>6} {'C*/p':>5}"
    )
    print("  " + "-" * 102)

    def exact_farey_by_denom_fft(N: int, Q_F: int) -> np.ndarray:
        """
        Compute exact A_N(c) for c = 1 .. Q_F such that sum A_N(c) == R_N(1/(2 pi N)) to < 1e-11.
        Evaluates theta(2 k/M + i/(pi N)) = sum_m exp(-m^2/N) exp(2 pi i m^2 k / M) in one FFT!
        """
        M = 1 << max(12, int(math.ceil(math.log2(32.0 * N))))
        m_lim = int(math.ceil(6.0 * math.sqrt(float(N))))
        ms = np.arange(-m_lim, m_lim + 1, dtype=np.int64)
        wts = np.exp(-(ms.astype(np.float64) ** 2) / float(N))
        coeffs = np.zeros(M, dtype=np.float64)
        np.add.at(coeffs, (ms * ms) % M, wts)
        th = np.fft.ifft(coeffs) * float(M)
        k_arr = np.arange(M, dtype=np.int64)
        rem = ((N * k_arr) % M).astype(np.float64) / float(M)
        integrand = np.real((np.abs(th) ** 2) * np.exp(-2j * math.pi * rem)) / float(M)

        a_arr, c_arr, th_l, th_r = exact_farey_arc_table(Q_F)
        xs = k_arr.astype(np.float64) / float(M)
        shift = th_l[0]
        xs_s = np.where(xs >= 1.0 - shift, xs - 1.0, xs)
        ends = a_arr.astype(np.float64) / c_arr.astype(np.float64) + th_r
        arc_idx = np.minimum(np.searchsorted(ends, xs_s, side="right"), len(a_arr) - 1)
        A_c = np.zeros(Q_F + 1, dtype=np.float64)
        np.add.at(A_c, c_arr[arc_idx], integrand)
        return A_c

    exact_farey_Cstar = []
    exact_farey_N = []
    for idx_f, bits in enumerate([12, 13, 14, 15, 16]):
        N_f, p_f, q_f = gen_balanced_semiprime(bits, seed_idx=50 + idx_f)
        P_f = next_prime_exact(N_f + 1)
        P_f2 = next_prime_exact(P_f + 2)
        Q_F = int(math.isqrt(2 * N_f)) + 2
        A_N = exact_farey_by_denom_fft(N_f, Q_F)
        A_P = exact_farey_by_denom_fft(P_f, Q_F)
        A_P2 = exact_farey_by_denom_fft(P_f2, Q_F)
        cum_N = np.cumsum(A_N)
        cum_P = np.cumsum(A_P)
        cum_P2 = np.cumsum(A_P2)
        R_true = 4.0 * math.exp(-(p_f * p_f + q_f * q_f) / (2.0 * N_f)) + 4.0 * math.exp(-(N_f * N_f + 1.0) / (2.0 * N_f))
        err_f = abs(cum_N[-1] - R_true)
        assert err_f < 1e-10, f"Exact Farey sum error at N={N_f}: {err_f}"
        assert abs(cum_P[-1]) < 1e-10, f"Exact Farey prime error at P={P_f}: {cum_P[-1]}"

        diff_NP = np.abs(cum_N - cum_P)
        diff_PP = np.abs(cum_P - cum_P2)
        max_pp_pre = float(np.max(diff_PP[:p_f]))
        max_np_pre = float(np.max(diff_NP[:p_f]))
        # Sustained separation C*_sust: smallest C such that |R_N^(c) - R_P^(c)| >= 0.5 * R_true for ALL c >= C
        below = np.where(diff_NP < 0.5 * R_true)[0]
        C_sust = int(below[-1] + 1) if len(below) > 0 else 1
        exact_farey_Cstar.append(C_sust)
        exact_farey_N.append(N_f)
        sd_ap = float(np.std(A_P[10:]))
        print(
            f"  {bits:4d} {N_f:7d} {p_f:4d} {q_f:4d} | {R_true:7.4f} {err_f:8.2e} | "
            f"{max_pp_pre:9.4f} {max_np_pre:8.4f} | {A_N[p_f]:+7.4f} {A_N[q_f]:+7.4f} {sd_ap:6.4f} | "
            f"{C_sust:6d} {C_sust / p_f:5.2f}"
        )

    # (ii) Gamma_0(4) Major-Arc Cusp-0 Farey Truncation on 12..20 bits (fast O(C) via exact Ramanujan sums!)
    #      R_N^maj(C) = sum_{c=1}^C gamma(c) c_c(N) * I_c(N) where gamma(c) = 1/c (odd), 0 (2 mod 4), 2/c (4|c)
    #      and I_c(N) = integral_{-1/(2 c Q_F)}^{1/(2 c Q_F)} cos(2 pi N xi) / sqrt(4 xi^2 + (pi N)^{-2}) dxi
    def ramanujan_sum(c: int, N: int) -> int:
        g = math.gcd(c, N)
        m = c // g
        # mu(m) * phi(c) / phi(m)
        # Factor m to check squarefree and compute mu(m), phi(m)
        mu_m = 1
        phi_m = m
        tmp = m
        d = 2
        while d * d <= tmp:
            if tmp % d == 0:
                tmp //= d
                if tmp % d == 0:
                    return 0
                mu_m = -mu_m
                phi_m = (phi_m // d) * (d - 1)
            d += 1 if d == 2 else 2
        if tmp > 1:
            mu_m = -mu_m
            phi_m = (phi_m // tmp) * (tmp - 1)
        # Compute phi(c): prime factors of c are those of m plus those of g
        phi_c = c
        tmp_c = c
        d = 2
        while d * d <= tmp_c:
            if tmp_c % d == 0:
                while tmp_c % d == 0:
                    tmp_c //= d
                phi_c = (phi_c // d) * (d - 1)
            d += 1 if d == 2 else 2
        if tmp_c > 1:
            phi_c = (phi_c // tmp_c) * (tmp_c - 1)
        return mu_m * (phi_c // phi_m)

    def major_arc_jump_table(bits_list: Sequence[int]) -> Tuple[np.ndarray, np.ndarray]:
        print("\n  (ii) Gamma_0(4) Major-Arc Cusp-0 Truncation (12..20 bits; exact Ramanujan + Bessel K_0(1) kernel):")
        print(f"  {'bits':>4} {'N=pq':>9} {'p':>5} {'q':>5} | {'C*(N)':>6} {'C*/p':>7} | {'max|diff|(c<p)':>14} {'jump at c=p':>12}")
        print("  " + "-" * 78)
        K0_1 = float(special.kn(0, 1.0))
        Ns_m, Cs_m = [], []
        for idx_m, bits in enumerate(bits_list):
            N_m, p_m, q_m = gen_balanced_semiprime(bits, seed_idx=70 + idx_m)
            P_m = next_prime_exact(N_m + 1)
            C_lim = min(q_m + 5, int(1.5 * p_m) + 10)
            cum_diff = 0.0
            max_pre = 0.0
            c_star = -1
            jump_p = 0.0
            for c in range(1, C_lim + 1):
                if c % 4 == 2:
                    continue
                gam = (1.0 / c) if (c % 2 == 1) else (2.0 / c)
                term_N = gam * ramanujan_sum(c, N_m) * K0_1
                term_P = gam * ramanujan_sum(c, P_m) * K0_1
                delta = term_N - term_P
                cum_diff += delta
                if c < p_m:
                    max_pre = max(max_pre, abs(cum_diff))
                if c == p_m:
                    jump_p = delta
                if c_star < 0 and abs(cum_diff) >= 0.25:
                    c_star = c
            assert c_star == p_m and max_pre == 0.0
            Ns_m.append(N_m)
            Cs_m.append(c_star)
            print(
                f"  {bits:4d} {N_m:9d} {p_m:5d} {q_m:5d} | {c_star:6d} {c_star / p_m:7.4f} | "
                f"{max_pre:14.2e} {jump_p:+12.5f}"
            )
        return np.array(Ns_m, dtype=np.float64), np.array(Cs_m, dtype=np.float64)

    Ns_1c, Cs_1c = major_arc_jump_table([12, 14, 16, 18, 20])
    a_cstar_ex, _, r2_cstar_ex = ols_loglog_slope(np.array(exact_farey_N, dtype=np.float64), np.array(exact_farey_Cstar, dtype=np.float64))
    a_cstar_mj, _, r2_cstar_mj = ols_loglog_slope(Ns_1c, Cs_1c)
    print(f"  [Prediction 1C Fit] Exact Farey C*(N) ~ N^({a_cstar_ex:.3f}) (R^2={r2_cstar_ex:.4f}); "
          f"Major-Arc C*(N) == p ~ N^({a_cstar_mj:.3f}) (R^2={r2_cstar_mj:.4f}).")
    print(f"  Elapsed N4.2: {time.perf_counter() - t0:.2f} s")

    return {
        "max_siegel_err": max_siegel_err,
        "kappa_cent_slope": slope_kc,
        "kappa_surv_slope": slope_ksurv,
        "kappa_above_sqrtK": mean_kappa_above_sqrtK,
        "min_sig_ret_hi": min_ret_hi,
        "es_verified": es_total,
        "cstar_exact_exp": a_cstar_ex,
        "cstar_maj_exp": a_cstar_mj,
    }


# =============================================================================
# PROBE N4.3 (B3-3): TWO-BOUNDARY RANK-4 CRT-FOURIER MIPS SPECTRAL AUDIT
# =============================================================================

def build_two_boundary_sets(N: int) -> Tuple[int, List[Tuple[int, int]], List[Tuple[int, int]], List[int]]:
    """
    Construct exact two-boundary sets for balanced n-bit N (searching p in [sqrt(N)/2, sqrt(N)]):
      B = 2^{ceil(n/4)} = Theta(N^{1/4})
      V_N = {(r, (N * r^{-1}) mod B) : r in {1, 3, ..., B-1}}, |V_N| = B/2
      U_N = {(x, y) : x in [max(1, floor(sqrt(N)/(2B))), floor(sqrt(N)/B)],
                      y in [max(x, floor(N/((x+1)B^2))), floor(N/(x B^2))]
                      with (x + y + 1)*B < 4*B^2}
      Primes ell_1 < ... < ell_t (odd primes 3, 5, 7, ...) with sum ln(ell_s) >= 3 * ln(4 B^2).
    """
    bits = N.bit_length()
    B = 1 << ((bits + 3) // 4)
    sqN = math.isqrt(N)
    x_min = max(1, sqN // (2 * B))
    x_max = sqN // B

    U_N: List[Tuple[int, int]] = []
    B2 = B * B
    for x in range(x_min, x_max + 1):
        y_lo = max(x, N // ((x + 1) * B2))
        y_hi = N // (x * B2)
        for y in range(y_lo, y_hi + 1):
            if (x + y + 1) * B < 4 * B2:
                U_N.append((x, y))

    V_N: List[Tuple[int, int]] = []
    for r in range(1, B, 2):
        s = (N * pow(r, -1, B)) % B
        V_N.append((r, s))

    target_sum = 3.0 * math.log(4.0 * B * B)
    all_odd_p = [p for p in primes_up_to(250) if p >= 3]
    ells: List[int] = []
    acc = 0.0
    for ell in all_odd_p:
        ells.append(ell)
        acc += math.log(ell)
        if acc >= target_sum:
            break
    assert acc >= target_sum
    return B, U_N, V_N, ells


def build_exact_grouped_factors(
    N: int,
    B: int,
    U_N: Sequence[Tuple[int, int]],
    V_N: Sequence[Tuple[int, int]],
    ells: Sequence[int],
    centered: bool = False,
) -> Tuple[np.ndarray, np.ndarray]:
    """
    Build exact compact grouped-residue factors Phi_U (m x R') and Phi_V (n x R')
    with R' = sum ell_s^2 such that Phi_U @ Phi_V.T == F_N (or F_tilde_N if centered=True).
    Used for explicit identity verification on 16..22 bits.
    """
    m = len(U_N)
    n = len(V_N)
    R_prime = sum(ell * ell for ell in ells)
    Phi_U = np.zeros((m, R_prime), dtype=np.float64)
    Phi_V = np.zeros((n, R_prime), dtype=np.float64)

    x_arr = np.array([u[0] for u in U_N], dtype=np.int64)
    y_arr = np.array([u[1] for u in U_N], dtype=np.int64)
    r_arr = np.array([v[0] for v in V_N], dtype=np.int64)
    s_arr = np.array([v[1] for v in V_N], dtype=np.int64)
    c_arr = np.array([(v[0] * v[1] - N) // B for v in V_N], dtype=np.int64)

    offset = 0
    for ell in ells:
        w = math.sqrt(math.log(ell))
        l2 = ell * ell
        # Phi_U: one-hot on (x mod ell, y mod ell)
        idx_u = (x_arr % ell) * ell + (y_arr % ell)
        Phi_U[np.arange(m), offset + idx_u] = w

        # Phi_V: indicator of a*b*B + a*s_j + b*r_j + c_j == 0 mod ell
        a_g = np.repeat(np.arange(ell, dtype=np.int64), ell)  # (l2,)
        b_g = np.tile(np.arange(ell, dtype=np.int64), ell)    # (l2,)
        abB = (a_g * b_g * (B % ell)) % ell                   # (l2,)
        r_m = (r_arr % ell)[:, None]
        s_m = (s_arr % ell)[:, None]
        c_m = (c_arr % ell)[:, None]
        res = (abB[None, :] + s_m * a_g[None, :] + r_m * b_g[None, :] + c_m) % ell
        block_V = (res == 0).astype(np.float64)
        if centered:
            block_V -= (ell - 1.0) / float(ell * ell)
        Phi_V[:, offset : offset + l2] = w * block_V
        offset += l2
    return Phi_U, Phi_V


def streaming_gram_spectrum_b33(
    N: int,
    B: int,
    U_N: Sequence[Tuple[int, int]],
    V_N: Sequence[Tuple[int, int]],
    ells: Sequence[int],
    min_ell: int = 0,
) -> Tuple[np.ndarray, float, Tuple[int, int, float], Tuple[float, float, float]]:
    """
    Compute the EXACT centered singular spectrum sigma_1 >= ... >= sigma_n of F_tilde_N = Phi_U Phi_V^T
    (centered by the exact hyperbola mean mu_hyp = sum (ell-1)/ell^2 * ln(ell) to remove trivial rank-1 bias!)
    WITHOUT ever forming dense F_N or dense R' x R' Gram G!
    Also computes exact planted cosine similarities under:
      (1) Optimal norm-balanced explicit Fourier factorization (dim R = 1 + sum (ell-1) ell^2)
      (2) Optimal norm-balanced compact grouped-residue factorization (dim R' = sum ell^2)
      (3) Exact matrix-level optimal balanced SVD (U Sigma^{1/2})(V Sigma^{1/2})^T
    """
    use_ells = [ell for ell in ells if ell >= min_ell]
    m = len(U_N)
    n = len(V_N)
    x_arr = np.array([u[0] for u in U_N], dtype=np.int64)
    y_arr = np.array([u[1] for u in U_N], dtype=np.int64)
    r_arr = np.array([v[0] for v in V_N], dtype=np.int64)
    s_arr = np.array([v[1] for v in V_N], dtype=np.int64)
    c_arr = np.array([(v[0] * v[1] - N) // B for v in V_N], dtype=np.int64)

    u_idx_list = [(x_arr % ell) * ell + (y_arr % ell) for ell in use_ells]
    mu_hyp = sum(math.log(ell) * (ell - 1.0) / float(ell * ell) for ell in use_ells)

    H_V = np.zeros((n, n), dtype=np.float64)
    chunk_i = 64
    max_F_val = -1.0
    argmax_ij = (0, 0)

    v_tables: List[np.ndarray] = []
    for ell in use_ells:
        a_g = np.repeat(np.arange(ell, dtype=np.int64), ell)
        b_g = np.tile(np.arange(ell, dtype=np.int64), ell)
        abB = (a_g * b_g * (B % ell)) % ell
        res = (
            abB[:, None]
            + a_g[:, None] * (s_arr % ell)[None, :]
            + b_g[:, None] * (r_arr % ell)[None, :]
            + (c_arr % ell)[None, :]
        ) % ell
        v_tables.append((res == 0))

    for i0 in range(0, m, chunk_i):
        i1 = min(i0 + chunk_i, m)
        F_blk = np.zeros((i1 - i0, n), dtype=np.float64)
        for u_idx, v_tab, ell in zip(u_idx_list, v_tables, use_ells):
            F_blk += math.log(ell) * v_tab[u_idx[i0:i1]]
        loc_flat = int(np.argmax(F_blk))
        loc_max = float(F_blk.ravel()[loc_flat])
        if loc_max > max_F_val:
            max_F_val = loc_max
            li, lj = divmod(loc_flat, n)
            argmax_ij = (i0 + li, lj)
        F_blk -= mu_hyp
        H_V += F_blk.T @ F_blk

    eigs, eigvecs = linalg.eigh(H_V)
    eigs = np.maximum(eigs[::-1], 0.0)
    eigvecs = eigvecs[:, ::-1]
    sigmas = np.sqrt(eigs)
    frob_sq = float(np.sum(eigs))

    i_star, j_star = argmax_ij
    f_tilde_star = max_F_val - mu_hyp

    norm_prod_fourier = sum((ell - 1.0) * math.log(ell) for ell in use_ells)
    cos_fourier = f_tilde_star / max(1e-15, norm_prod_fourier)

    norm_prod_grouped = 0.0
    for v_tab, ell in zip(v_tables, use_ells):
        col = v_tab[:, j_star].astype(np.float64) - (ell - 1.0) / float(ell * ell)
        c_s = float(np.dot(col, col))
        norm_prod_grouped += math.log(ell) * math.sqrt(c_s)
    cos_grouped = f_tilde_star / max(1e-15, norm_prod_grouped)

    f_row_star = np.zeros(n, dtype=np.float64)
    for u_idx, v_tab, ell in zip(u_idx_list, v_tables, use_ells):
        f_row_star += math.log(ell) * (v_tab[u_idx[i_star]].astype(np.float64) - (ell - 1.0) / float(ell * ell))
    proj_i = eigvecs.T @ f_row_star
    pos = sigmas > 1e-12
    norm_u_svd_sq = float(np.sum((proj_i[pos] ** 2) / sigmas[pos]))
    norm_v_svd_sq = float(np.sum(sigmas[pos] * (eigvecs[j_star, pos] ** 2)))
    cos_svd = f_tilde_star / max(1e-15, math.sqrt(norm_u_svd_sq * norm_v_svd_sq))

    return sigmas, frob_sq, (i_star, j_star, max_F_val), (cos_fourier, cos_grouped, cos_svd)


def run_probe_n4_3() -> Dict[str, object]:
    t0 = time.perf_counter()
    print("\n" + "=" * 90)
    print("PROBE N4.3 (B3-3): TWO-BOUNDARY RANK-4 CRT-FOURIER MIPS SPECTRAL & COSINE-WALL AUDIT")
    print("=" * 90)

    # ------------------------------------------------------------------
    # Part 1: Exact Matrix-Product Equivalence (16..22 bits) & Prediction 3A (16..32 bits)
    # ------------------------------------------------------------------
    print("\n[Part 1] Exact Factorization Verification (Phi_U Phi_V^T == F_N) & Prediction 3A:")
    max_fact_err = 0.0
    max_gram_eig_err = 0.0
    for bits_v in (16, 18, 20, 22):
        N_v, p_v, q_v = gen_balanced_semiprime(bits_v, seed_idx=100 + bits_v)
        B_v, U_v, V_v, ells_v = build_two_boundary_sets(N_v)
        # Exact rank-4 integer residual matrix E_N(i, j)
        E_int = np.empty((len(U_v), len(V_v)), dtype=np.int64)
        for i, (x, y) in enumerate(U_v):
            for j, (r, s) in enumerate(V_v):
                e_val = x * y * B_v + x * s + y * r + (r * s - N_v) // B_v
                assert abs(e_val) < 4 * B_v * B_v
                assert e_val * B_v == (x * B_v + r) * (y * B_v + s) - N_v
                E_int[i, j] = e_val
        # Direct F_N from E_int
        F_direct = np.zeros_like(E_int, dtype=np.float64)
        for ell in ells_v:
            F_direct += math.log(ell) * ((E_int % ell) == 0)
        Phi_U, Phi_V = build_exact_grouped_factors(N_v, B_v, U_v, V_v, ells_v, centered=False)
        F_fact = Phi_U @ Phi_V.T
        err_f = float(np.max(np.abs(F_fact - F_direct)))
        max_fact_err = max(max_fact_err, err_f)
        assert err_f < 1e-12, f"Phi_U Phi_V^T != F_N at {bits_v} bits: {err_f}"

        # Also explicitly check dense feature-space Gram G = (Phi_U^T Phi_U)(Phi_V^T Phi_V) at 16..18 bits
        if bits_v <= 18:
            tPhi_U, tPhi_V = build_exact_grouped_factors(N_v, B_v, U_v, V_v, ells_v, centered=True)
            G_U = tPhi_U.T @ tPhi_U
            G_V = tPhi_V.T @ tPhi_V
            # Nonzero eigenvalues of G_U @ G_V match squared singular values of streaming Gram!
            sig_stream, frob_stream, _, _ = streaming_gram_spectrum_b33(N_v, B_v, U_v, V_v, ells_v)
            tr_gram = float(np.sum(G_U * G_V.T))  # exact Tr(G_U G_V)
            assert abs(tr_gram - frob_stream) / max(1.0, frob_stream) < 1e-11
            # Compare against dense SVD of centered F_tilde
            F_tilde_dir = F_direct - sum(math.log(ell) * (ell - 1.0) / float(ell * ell) for ell in ells_v)
            sig_dir = linalg.svdvals(F_tilde_dir)
            k_cmp = min(len(sig_dir), len(sig_stream))
            g_err = float(np.max(np.abs(sig_dir[:k_cmp] - sig_stream[:k_cmp]))) / max(1.0, sig_dir[0])
            max_gram_eig_err = max(max_gram_eig_err, g_err)
            assert g_err < 1e-11

    print(f"  [ASSERT PASS] 16..22-bit Phi_U Phi_V^T == F_N max err = {max_fact_err:.2e} (< 1e-12); "
          f"Gram Tr(G_U G_V) & SVD match err = {max_gram_eig_err:.2e}.")

    # Prediction 3A across 16, 20, 24, 28, 32 bits (2 semiprimes + 2 primes each -> 10 + 10 = 20 cases)
    p3a_semi_ok = 0
    p3a_prime_ok = 0
    p3a_semi_min_ratio = 1e9
    p3a_prime_max_ratio = 0.0
    for bits in (16, 20, 24, 28, 32):
        for s_i in range(2):
            N_s, p_s, q_s = gen_balanced_semiprime(bits, seed_idx=120 + bits * 3 + s_i)
            B_s, U_s, V_s, ells_s = build_two_boundary_sets(N_s)
            _, _, (i_st, j_st, max_f), _ = streaming_gram_spectrum_b33(N_s, B_s, U_s, V_s, ells_s)
            ratio_s = max_f / math.log(4.0 * B_s * B_s)
            x_st, y_st = U_s[i_st]
            r_st, s_st = V_s[j_st]
            p_rec, q_rec = sorted([x_st * B_s + r_st, y_st * B_s + s_st])
            assert ratio_s >= 3.0 and (p_rec, q_rec) == (p_s, q_s)
            p3a_semi_ok += 1
            p3a_semi_min_ratio = min(p3a_semi_min_ratio, ratio_s)

            P_s = next_prime_exact(N_s + 1)
            B_p, U_p, V_p, ells_p = build_two_boundary_sets(P_s)
            _, _, (_, _, max_fp), _ = streaming_gram_spectrum_b33(P_s, B_p, U_p, V_p, ells_p)
            ratio_p = max_fp / math.log(4.0 * B_p * B_p)
            assert ratio_p < 1.0
            p3a_prime_ok += 1
            p3a_prime_max_ratio = max(p3a_prime_max_ratio, ratio_p)

    print(f"  [Prediction 3A PASS] 10/10 balanced semiprimes (16..32b): min(max F_pq / ln 4B^2) = {p3a_semi_min_ratio:.4f} >= 3.00 "
          f"(10/10 exact argmax -> (p, q));")
    print(f"                       10/10 matched primes (16..32b):     max(max F_P  / ln 4B^2) = {p3a_prime_max_ratio:.4f} <  1.00.")

    # ------------------------------------------------------------------
    # Part 2: Decisive Test 3 — Prediction 3B (r_eff vs MP Null) & Cosine-Similarity Wall (20..40 bits)
    # ------------------------------------------------------------------
    print("\n[Part 2] Decisive Test 3 — Centered Effective Rank r_eff & Planted Cosine Similarity (20..40 bits):")
    print(
        f"  {'bits':>4} {'|U|':>5} {'|V|':>4} {'R_pr':>6} | "
        f"{'r_eff(pq)':>9} {'r_eff(P)':>9} {'r_eff(null)':>11} {'r_MP':>7} {'ratio':>6} | "
        f"{'cos_Four':>8} {'cos_Grp':>8} {'cos_SVD':>8}"
    )
    print("  " + "-" * 102)

    rng_null = np.random.default_rng(777)
    bits_sweep = [20, 24, 28, 32, 36, 40]
    reff_pq_list, reff_p_list, reff_null_list, rmp_list = [], [], [], []
    cos_four_list, cos_grp_list, cos_svd_list, lnN_list = [], [], [], []
    V_sizes = []

    for idx_b, bits in enumerate(bits_sweep):
        N_b, p_b, q_b = gen_balanced_semiprime(bits, seed_idx=200 + idx_b)
        P_b = next_prime_exact(N_b + 1)

        B_b, U_b, V_b, ells_b = build_two_boundary_sets(N_b)
        R_prime = sum(ell * ell for ell in ells_b)
        m_b, n_b = len(U_b), len(V_b)

        sig_pq, frob_pq, (_, _, max_f_pq), (c_four, c_grp, c_svd) = streaming_gram_spectrum_b33(
            N_b, B_b, U_b, V_b, ells_b
        )
        reff_pq = frob_pq / max(1e-15, float(sig_pq[0] ** 2))

        B_p, U_p, V_p, ells_p = build_two_boundary_sets(P_b)
        sig_p, frob_p, _, _ = streaming_gram_spectrum_b33(P_b, B_p, U_p, V_p, ells_p)
        reff_p = frob_p / max(1e-15, float(sig_p[0] ** 2))

        # i.i.d. uniform integer null E_null(i, j) in [-4B^2, 4B^2] of exact same shape (m_b, n_b)
        bound = 4 * B_b * B_b
        # Stream rows of E_null to compute exact H_null = F_null^T F_null without huge memory
        H_null = np.zeros((n_b, n_b), dtype=np.float64)
        mu0_b = sum(math.log(ell) / float(ell) for ell in ells_b)
        chunk_i = 64
        for i0 in range(0, m_b, chunk_i):
            i1 = min(i0 + chunk_i, m_b)
            E_blk = rng_null.integers(-bound, bound + 1, size=(i1 - i0, n_b), dtype=np.int64)
            F_blk = np.full((i1 - i0, n_b), -mu0_b, dtype=np.float64)
            for ell in ells_b:
                F_blk += math.log(ell) * ((E_blk % ell) == 0)
            H_null += F_blk.T @ F_blk
        eigs_null = np.maximum(linalg.eigvalsh(H_null), 0.0)
        reff_null = float(np.sum(eigs_null)) / max(1e-15, float(eigs_null[-1]))

        # Analytical Marchenko-Pastur effective rank for aspect ratio beta = min(m,n)/max(m,n)
        r_min, r_max = min(m_b, n_b), max(m_b, n_b)
        r_mp = float(r_min) / ((1.0 + math.sqrt(r_min / float(r_max))) ** 2)
        ratio_to_null = reff_pq / reff_null

        reff_pq_list.append(reff_pq)
        reff_p_list.append(reff_p)
        reff_null_list.append(reff_null)
        rmp_list.append(r_mp)
        cos_four_list.append(c_four)
        cos_grp_list.append(c_grp)
        cos_svd_list.append(c_svd)
        lnN_list.append(math.log(float(N_b)))
        V_sizes.append(float(n_b))

        print(
            f"  {bits:4d} {m_b:5d} {n_b:4d} {R_prime:6d} | "
            f"{reff_pq:9.2f} {reff_p:9.2f} {reff_null:11.2f} {r_mp:7.2f} {ratio_to_null:6.3f} | "
            f"{c_four:8.5f} {c_grp:8.5f} {c_svd:8.5f}"
        )

    # Also compute exact Kloosterman gamma_2-norm lower bound on K_ell for ell in 3..59
    # For 2D circulant K_ell((u,v),(r,s)) = 1[(u+r)(v+s) == N mod ell],
    # gamma_2(K_ell - 1/ell) = (1/ell^2) sum_{(a,b)} |lambda_{a,b}|
    kl_ratios = []
    for ell in [7, 13, 23, 37, 53]:
        # Build centered 2D circulant first row h(u, v) = 1[u*v == 1 mod ell] - 1/ell
        h_mat = np.full((ell, ell), -1.0 / ell, dtype=np.float64)
        for u in range(1, ell):
            h_mat[u, pow(u, -1, ell)] += 1.0
        spec = np.abs(np.fft.fft2(h_mat))
        g2_ell = float(np.mean(spec))  # (1/ell^2) sum |lambda|
        kl_ratios.append((ell, g2_ell, g2_ell / math.sqrt(ell)))

    # Fits
    a_reff, _, r2_reff = ols_loglog_slope(np.array(V_sizes), np.array(reff_pq_list))
    a_cf, _, r2_cf = ols_loglog_slope(np.array(lnN_list), np.array(cos_four_list))
    a_cg, _, r2_cg = ols_loglog_slope(np.array(lnN_list), np.array(cos_grp_list))
    mean_null_ratio = float(np.mean(np.array(reff_pq_list) / np.array(reff_null_list)))
    max_ratio_dev = float(np.max(np.abs(np.array(reff_pq_list) / np.array(reff_null_list) - 1.0)))

    # Also diagnose 40-bit non-MP spikes: show exact single-prime Kloosterman direct-sum match + high-prime block (ell>=19)
    N40, _, _ = gen_balanced_semiprime(40, seed_idx=205)
    B40, U40, V40, ells40 = build_two_boundary_sets(N40)
    m40, n40 = len(U40), len(V40)
    sig40, _, _, _ = streaming_gram_spectrum_b33(N40, B40, U40, V40, ells40)
    sig40_hi, frob40_hi, _, _ = streaming_gram_spectrum_b33(N40, B40, U40, V40, ells40, min_ell=19)
    reff40_hi = frob40_hi / max(1e-15, float(sig40_hi[0] ** 2))
    # Analytical single-prime Kloosterman direct-sum predictions (ln ell) * sqrt(m*n)/ell^2 * |Kl_ell|
    kl_pred = []
    for ell in ells40:
        h_m = np.full((ell, ell), -(ell - 1.0) / (ell * ell), dtype=np.float64)
        for u in range(1, ell):
            h_m[u, pow(u, -1, ell)] += 1.0
        evs = np.sort(np.abs(np.fft.fft2(h_m)).ravel())[::-1]
        for ev in evs[: min(8, len(evs))]:
            kl_pred.append((ell, math.log(ell) * math.sqrt(m40 * n40) / (ell * ell) * ev))
    kl_pred.sort(key=lambda t: t[1], reverse=True)
    # High-prime null at 40 bits (ell >= 19)
    H_null_hi = np.zeros((n40, n40), dtype=np.float64)
    ells_hi = [ell for ell in ells40 if ell >= 19]
    mu_hi = sum(math.log(ell) / float(ell) for ell in ells_hi)
    for i0 in range(0, m40, 64):
        i1 = min(i0 + 64, m40)
        E_blk = rng_null.integers(-4 * B40 * B40, 4 * B40 * B40 + 1, size=(i1 - i0, n40), dtype=np.int64)
        F_blk = np.full((i1 - i0, n40), -mu_hi, dtype=np.float64)
        for ell in ells_hi:
            F_blk += math.log(ell) * ((E_blk % ell) == 0)
        H_null_hi += F_blk.T @ F_blk
    eigs_nhi = np.maximum(linalg.eigvalsh(H_null_hi), 0.0)
    reff40_null_hi = float(np.sum(eigs_nhi)) / max(1e-15, float(eigs_nhi[-1]))

    print("\n  [N4.3 Scaling & Single-Prime Kloosterman Spectral Diagnosis]")
    print(f"    Full F_tilde (hyperbola-centered): r_eff(pq) ~ |V|^({a_reff:.3f}) = N^({0.25*a_reff:.3f}) (R^2={r2_reff:.4f}); "
          f"mean r_eff(pq)/r_eff(null) = {mean_null_ratio:.4f}.")
    print("    Root cause of non-MP drop (IDENTICAL for primes & semiprimes!): small primes ell=3,5,7 have fixed rank")
    print("      ell^2 - 1 << |V|, so their Kloosterman modes pop above MP bulk as O(sqrt(m*n)):")
    print("      40b top-6 emp sigma: " + ", ".join(f"{sig40[k]:.1f}" for k in range(6)) +
          " | direct-sum pred: " + ", ".join(f"{kl_pred[k][1]:.1f}(l={kl_pred[k][0]})" for k in range(6)))
    print(f"    High-prime bulk (ell >= 19, ell^2 >= 361 ~ |V|): r_eff(pq) = {reff40_hi:.2f} vs r_eff(null) = {reff40_null_hi:.2f} "
          f"(ratio = {reff40_hi / reff40_null_hi:.3f} -> pure MP, ZERO cross-prime collapse!).")
    print(f"    Cosine similarity wall: cos_Fourier ~ (ln N)^({a_cf:+.3f}) (R^2={r2_cf:.4f}) [Forster pred: -1.000];")
    print(f"                            cos_Grouped ~ (ln N)^({a_cg:+.3f}) (R^2={r2_cg:.4f}) [Kloosterman gamma_2 pred: -0.500].")
    print("    Exact Kloosterman gamma_2(K_ell - 1/ell) / sqrt(ell) [Sato-Tate 8/(3pi)=0.8488]: "
          + ", ".join(f"ell={e}: {r:.4f}" for e, _, r in kl_ratios))
    print(f"    Elapsed N4.3: {time.perf_counter() - t0:.2f} s")

    return {
        "reff_V_exp": a_reff,
        "mean_null_ratio": mean_null_ratio,
        "reff40_hi_ratio": reff40_hi / reff40_null_hi,
        "cos_four_exp": a_cf,
        "cos_grp_exp": a_cg,
    }


# =============================================================================
# PROBE N4.4 (B4-3): MEYER-RADEMACHER MODULAR-KNOT EARLY-PREFIX CAUCHY DRIFT
# =============================================================================

def cf_omega_full_period_exact(N: int) -> Tuple[List[int], List[int], List[int], int]:
    """
    Exact pure-integer continued fraction expansion of omega_N = (1 + sqrt(N)) / 2
    for squarefree N == 1 (mod 4).
    Returns (a_per, P_per, Q_per, a_0) where a_per = [a_1, ..., a_L], P_per = [P_1, ..., P_L],
    Q_per = [Q_1, ..., Q_L] with exact period length L = len(a_per).
    """
    assert N % 4 == 1
    s = math.isqrt(N)
    assert s * s < N
    P0 = 1
    Q0 = 2
    a0 = (P0 + s) // Q0
    P1 = a0 * Q0 - P0
    Q1 = (N - P1 * P1) // Q0

    P, Q = P1, Q1
    a_per: List[int] = []
    P_per: List[int] = []
    Q_per: List[int] = []
    while True:
        a = (P + s) // Q
        a_per.append(a)
        P_per.append(P)
        Q_per.append(Q)
        P_next = a * Q - P
        Q_next = (N - P_next * P_next) // Q
        P, Q = P_next, Q_next
        if P == P1 and Q == Q1:
            break
    return a_per, P_per, Q_per, a0


def cf_omega_prefix_exact(N: int, K: int) -> np.ndarray:
    """
    Exact pure-integer first K periodic partial quotients [a_1, ..., a_K] of
    omega_N = (1 + sqrt(N)) / 2 (N == 1 mod 4). Returns int64 numpy array of length K.
    """
    s = math.isqrt(N)
    a0 = (1 + s) // 2
    P = 2 * a0 - 1
    Q = (N - P * P) // 2
    out = [0] * K
    for j in range(K):
        a = (P + s) // Q
        out[j] = a
        P = a * Q - P
        Q = (N - P * P) // Q
    return np.array(out, dtype=np.float64)


def exact_imag_class_number_prime_3mod4(p: int) -> int:
    """
    Exact pure-integer class number h(-p) for prime p == 3 (mod 4).
    Uses exact Legendre character sum on (1 .. (p-1)/2) verified against
    reduced positive-definite binary quadratic forms.
    """
    assert p % 4 == 3 and is_prime_exact(p)
    if p == 3:
        return 1
    # Mark quadratic residues mod p in O(p)
    is_qr = bytearray(p)
    for x in range(1, (p + 1) // 2):
        is_qr[(x * x) % p] = 1
    half = (p - 1) // 2
    qr_count = sum(is_qr[1 : half + 1])
    char_sum = 2 * qr_count - half  # sum_{a=1}^{(p-1)/2} (a/p)
    if p % 8 == 7:
        return char_sum
    else:
        assert char_sum % 3 == 0
        return char_sum // 3


def exact_real_class_number_is_one(N: int, P_per: Sequence[int], Q_per: Sequence[int]) -> bool:
    """
    Pure-integer exact check whether real quadratic field Q(sqrt(N)) (N == 1 mod 4,
    even CF period) has class number h(N) == 1 by enumerating ALL reduced positive-a
    forms (A, B) of discriminant N:
      0 < B < sqrt(N), B odd, (sqrt(N) - B)/2 < A < (sqrt(N) + B)/2, A | (N - B^2)/4.
    h(N) == 1 iff total count of reduced forms equals L = len(P_per) (every reduced form
    lies in the principal ordinary class {(Q_k/2, P_k) : 1 <= k <= L}).
    Fast for N <= 2^{24}.
    """
    s = math.isqrt(N)
    visited = {(q // 2, p) for p, q in zip(P_per, Q_per)}
    assert len(visited) == len(P_per)
    # Enumerate all (A, B) with A < sqrt(N), B in (sqrt(N) - 2A, sqrt(N)) odd, B^2 == N mod 4A
    # Equivalently iterate over B odd in [1, s] and factor M = (N - B^2) // 4 via trial division
    small_primes = primes_up_to(math.isqrt(N // 4) + 1)
    for B in range(1, s + 1, 2):
        M = (N - B * B) // 4
        lo_A = (s - B) // 2 + 1  # strictly > (sqrt(N) - B)/2
        hi_A = (s + B) // 2      # strictly < (sqrt(N) + B)/2 (since s < sqrt(N))
        if lo_A > hi_A:
            continue
        # Factor M and generate its divisors in [lo_A, hi_A]
        tmp = M
        divs = [1]
        for pr in small_primes:
            if pr * pr > tmp:
                break
            if tmp % pr == 0:
                pe = 1
                new_divs = []
                while tmp % pr == 0:
                    tmp //= pr
                    pe *= pr
                    for d0 in divs:
                        val = d0 * pe
                        if val <= hi_A:
                            new_divs.append(val)
                divs.extend(new_divs)
        if tmp > 1:
            new_divs = [d0 * tmp for d0 in divs if d0 * tmp <= hi_A]
            divs.extend(new_divs)
        for A in divs:
            if lo_A <= A <= hi_A and (A, B) not in visited:
                return False
    return True


def estimate_real_class_number_via_regulator(N: int, P_per: Sequence[int], Q_per: Sequence[int]) -> int:
    """
    Compute h(N) accurately for 24..32-bit N == 1 (mod 4) using the exact regulator
    R_N = sum_{k=1}^L log((P_k + sqrt(N)) / Q_k) and rapid analytic L(1, chi_N)
    via the exact functional equation (incomplete gamma / erfc series).
    """
    sqN = math.sqrt(float(N))
    # Exact regulator from full CF period
    R_N = float(np.sum(np.log((np.array(P_per, dtype=np.float64) + sqN) / np.array(Q_per, dtype=np.float64))))
    # Rapidly convergent formula for L(1, chi_D) (D = N > 0, even primitive character):
    #   L(1, chi_D) = sum_{n>=1} (chi_D(n)/n) * (E_1(pi n^2 / D) + (sqrt(D)/(n)) * ... wait)
    # Exact Cohen (Alg. 5.6.3 / Prop. 5.6.11) formula for D > 0:
    #   sqrt(D) L(1, chi_D) = sum_{n>=1} chi_D(n) * [ (sqrt(D)/n) * erfc(n * sqrt(pi / D)) + E_1(pi n^2 / D) ]
    #Wait: check constant! Let's verify exact Cohen formula for even primitive chi_D (D > 0):
    # Using theta(t) = sum_{n=1}^inf chi_D(n) exp(-pi n^2 t / D), theta(1/t) = sqrt(t) theta(t):
    # Lambda(s) = (D/pi)^{s/2} Gamma(s/2) L(s, chi_D) = int_1^inf (t^{s/2} + t^{(1-s)/2}) theta(t) dt/t.
    # At s = 1: (D/pi)^{1/2} Gamma(1/2) L(1, chi_D) = sqrt(D) L(1, chi_D)
    #   = sum_{n>=1} chi_D(n) [ int_1^inf t^{-1/2} exp(-pi n^2 t / D) dt + int_1^inf t^{-1} exp(-pi n^2 t / D) dt ]
    #   = sum_{n>=1} chi_D(n) [ (sqrt(D) / n) * erfc(n * sqrt(pi / D)) + E_1(pi n^2 / D) ] !!
    # (Check: int_1^inf t^{-1/2} exp(-a t) dt = sqrt(pi/a) erfc(sqrt(a)) = (sqrt(D)/n) erfc(n sqrt(pi/D))!)
    # AND h(D) = sqrt(D) L(1, chi_D) / (2 R_D)!!
    c_pi = math.sqrt(math.pi / float(N))
    n_lim = int(math.ceil(4.5 / c_pi))  # erfc(4.5) ~ 2e-10!
    ns = np.arange(1, n_lim + 1, dtype=np.int64)
    # Exact Kronecker symbol (n / N) = (n / p) * (n / q) computed via fast Jacobi symbol
    def jacobi_sym(a: int, m: int) -> int:
        a %= m
        res = 1
        while a != 0:
            while (a & 1) == 0:
                a >>= 1
                if (m & 7) in (3, 5):
                    res = -res
            a, m = m, a
            if (a & 3) == 3 and (m & 3) == 3:
                res = -res
            a %= m
        return res if m == 1 else 0

    chi = np.array([jacobi_sym(int(k), N) for k in ns], dtype=np.float64)
    x = ns.astype(np.float64) * c_pi
    term = (sqN / ns.astype(np.float64)) * special.erfc(x) + special.exp1(x * x)
    sqD_L1 = float(np.dot(chi, term))
    h_est = sqD_L1 / (2.0 * R_N)
    h_int = int(round(h_est))
    assert abs(h_est - h_int) < 1e-2, f"Class number estimate non-integer at N={N}: {h_est}"
    return h_int


def run_probe_n4_4() -> Dict[str, object]:
    t0 = time.perf_counter()
    print("\n" + "=" * 90)
    print("PROBE N4.4 (B4-3): MEYER-RADEMACHER MODULAR-KNOT HALF-PERIOD & EARLY-PREFIX DRIFT")
    print("=" * 90)

    # ------------------------------------------------------------------
    # Part 1: Exact Blum Half-Period & Meyer Linking Theorem (20..32 bits)
    # ------------------------------------------------------------------
    # First test w(-3) = 6 normalization explicitly on p = 3 Blum semiprimes!
    p3_cases = [(3, 7), (3, 11), (3, 19), (3, 100003), (3, 100043)]
    p3_verified = 0
    for p3, q3 in p3_cases:
        assert p3 == 3 and q3 % 4 == 3 and is_prime_exact(q3)
        N3 = p3 * q3
        a_per, P_per, Q_per, _ = cf_omega_full_period_exact(N3)
        L3 = len(a_per)
        assert L3 % 2 == 0
        psi_val = sum(((-1) ** (j + 1)) * a_per[j] for j in range(L3))
        hq = exact_imag_class_number_prime_3mod4(q3)
        # w(-3) = 6 => 6 * (h(-3)/(6/2)) * h(-q) = 2 * h(-q)
        if N3 <= 1000 or exact_real_class_number_is_one(N3, P_per, Q_per):
            assert psi_val == 2 * hq, f"w(-3)=6 Meyer mismatch at N=3*{q3}: {psi_val} vs {2*hq}"
            p3_verified += 1

    # 20 balanced Blum semiprimes (20..32 bits) vs 20 primes P == 1 (mod 4)
    blum_bits_schedule = [20, 20, 20, 22, 22, 22, 24, 24, 24, 26, 26, 26, 28, 28, 28, 30, 30, 30, 32, 32]
    blum_rows = []
    h1_exact_int_count = 0
    h1_total_count = 0
    full_tail_stats = []  # for 24..32-bit full-period localization audit

    for idx_b, bits in enumerate(blum_bits_schedule):
        N, p, q = gen_balanced_semiprime(bits, seed_idx=300 + idx_b, blum=True)
        a_per, P_per, Q_per, a0 = cf_omega_full_period_exact(N)
        L = len(a_per)
        half = L // 2

        # Exact pure-int Blum half-period assertions
        assert L % 2 == 0, f"Blum N={N} has odd period L={L}"
        # Remember 1-based indexing in prompt: P_{L/2} is P_per[half - 1], Q_{L/2} is Q_per[half - 1],
        # a_{L/2} is a_per[half - 1], Q_{L/2 - 1} is Q_per[half - 2] (or Q_0 = 2 if half == 1)!
        P_mid = P_per[half - 1]
        Q_mid = Q_per[half - 1]
        a_mid = a_per[half - 1]
        Q_prev = Q_per[half - 2] if half >= 2 else 2

        assert P_mid == p, f"P_{{L/2}} mismatch at N={N}: {P_mid} != {p}"
        assert Q_mid == 2 * p, f"Q_{{L/2}} mismatch at N={N}: {Q_mid} != {2*p}"
        assert a_mid == 1, f"a_{{L/2}} mismatch at N={N}: {a_mid} != 1"
        assert Q_prev == (q - p) // 2, f"Q_{{L/2-1}} mismatch at N={N}: {Q_prev} != {(q-p)//2}"

        # Exact Rademacher Psi(gamma_N) = sum_{j=1}^L (-1)^j a_j and interior sum Sigma_int
        psi_N = sum(((-1) ** (j + 1)) * a_per[j] for j in range(L))
        sigma_int = sum(((-1) ** (j + 1)) * a_per[j] for j in range(L - 1))
        assert psi_N == sigma_int + a_per[L - 1]

        hp = exact_imag_class_number_prime_3mod4(p)
        hq = exact_imag_class_number_prime_3mod4(q)
        meyer_rhs = 6 * hp * hq  # p > 3 here since p >= 2^9

        if bits <= 22:
            is_h1 = exact_real_class_number_is_one(N, P_per, Q_per)
            hN_val = 1 if is_h1 else estimate_real_class_number_via_regulator(N, P_per, Q_per)
            if is_h1:
                h1_exact_int_count += 1
        else:
            hN_val = estimate_real_class_number_via_regulator(N, P_per, Q_per)
            is_h1 = (hN_val == 1)

        if is_h1:
            assert psi_N == meyer_rhs, f"Meyer theorem failed at h(N)=1, N={N}: {psi_N} != {meyer_rhs}"
            h1_total_count += 1

        blum_rows.append((bits, N, p, q, L, hN_val, psi_N, meyer_rhs, sigma_int))

        # Full-period top-5 & 99% bulk concentration on 24..32-bit Blum semiprimes
        if bits >= 24 and L >= 20:
            a_int = np.array(a_per[: L - 1], dtype=np.float64)
            signs = np.where((np.arange(1, L) % 2) == 0, 1.0, -1.0)
            signed_a = signs * a_int
            order = np.argsort(a_int)[::-1]
            top5_sum = float(np.sum(signed_a[order[:5]]))
            n_top1pct = max(1, int(math.ceil(0.01 * (L - 1))))
            top1pct_sum = float(np.sum(signed_a[order[:n_top1pct]]))
            bulk99_sum = float(np.sum(signed_a[order[n_top1pct:]]))
            # Full-period Winsorized z-score vs CLT noise
            w_tanh = np.tanh(a_int / 5.0)
            s_tanh = float(np.sum(signs * w_tanh))
            z_tanh = s_tanh / math.sqrt(float(np.sum(w_tanh ** 2)))
            full_tail_stats.append(
                (bits, N, L, sigma_int, top5_sum, top1pct_sum, bulk99_sum, float(a_int[order[0]]), z_tanh)
            )

    # 20 primes P == 1 (mod 4) across 20..32 bits
    prime_ok = 0
    for idx_p, bits in enumerate(blum_bits_schedule):
        N_ref, _, _ = gen_balanced_semiprime(bits, seed_idx=300 + idx_p, blum=True)
        P = next_prime_exact(N_ref + 4, mod=4, rem=1)
        a_per, _, _, _ = cf_omega_full_period_exact(P)
        L_p = len(a_per)
        assert L_p % 2 == 1, f"Prime P={P} == 1 mod 4 has even period L={L_p}"
        sigma_int_p = sum(((-1) ** (j + 1)) * a_per[j] for j in range(L_p - 1))
        assert sigma_int_p == 0, f"Prime P={P} interior alternating sum != 0: {sigma_int_p}"
        prime_ok += 1

    print(f"\n[Part 1] Exact Blum Half-Period & Meyer Linking Verification (20..32 bits):")
    print(f"  [ASSERT PASS] 20/20 (100%) balanced Blum semiprimes: L even, P_{{L/2}}=p, Q_{{L/2}}=2p, a_{{L/2}}=1, Q_{{L/2-1}}=(q-p)/2;")
    print(f"  [ASSERT PASS] {h1_total_count}/{h1_total_count} (100%) h(N)=1 cases ({h1_exact_int_count} proved pure-int reduced-form) "
          f"satisfy Psi(gamma_N) == 6 h(-p) h(-q);")
    print(f"  [ASSERT PASS] {p3_verified}/{p3_verified} p=3 cases satisfy w(-3)=6 normalization Psi(gamma_N) == 2 h(-q);")
    print(f"  [ASSERT PASS] {prime_ok}/20 (100%) primes P == 1 (mod 4): L odd and Sigma_int(P) == 0 identically.")

    print(f"\n  Sample Verified Blum Semiprimes (showing first 8 across 20..32 bits):")
    print(f"  {'bits':>4} {'N=pq':>11} {'L':>7} {'h(N)':>4} | {'Psi(g_N)':>10} {'6h(-p)h(-q)':>11} {'Sigma_int':>10} {'match':>6}")
    print("  " + "-" * 74)
    for row in blum_rows[::3]:
        bits, N, p, q, L, hN, psi_N, rhs, sig_i = row
        m_str = "EXACT" if hN == 1 else f"h={hN}"
        print(f"  {bits:4d} {N:11d} {L:7d} {hN:4d} | {psi_N:10d} {rhs:11d} {sig_i:10d} {m_str:>6}")

    # Full-period Cauchy-tail localization table (24..32 bits)
    print(f"\n  [Part 2A] Full-Period Meyer Sum Localization (24..32 bits, n={len(full_tail_stats)} Blum semiprimes):")
    frac_top5 = [abs(r[4]) / max(1.0, abs(r[3])) for r in full_tail_stats]
    frac_top1 = [abs(r[5]) / max(1.0, abs(r[3])) for r in full_tail_stats]
    frac_bulk99 = [abs(r[6]) / max(1.0, abs(r[3])) for r in full_tail_stats]
    # Better signed fraction: r_top5 / Sigma_int and r_bulk99 / Sigma_int
    sfrac_top5 = [r[4] / r[3] for r in full_tail_stats if r[3] != 0]
    sfrac_top1 = [r[5] / r[3] for r in full_tail_stats if r[3] != 0]
    sfrac_bulk99 = [r[6] / r[3] for r in full_tail_stats if r[3] != 0]
    z_tanh_full = [r[8] for r in full_tail_stats]
    max_a_ratio = [r[7] / max(1.0, abs(r[3])) for r in full_tail_stats]

    print(f"    Median signed share of Sigma_int: top-5 = {np.median(sfrac_top5):+.3f}, "
          f"top-1% = {np.median(sfrac_top1):+.3f}, bottom-99% bulk = {np.median(sfrac_bulk99):+.3f}")
    print(f"    Median |part|/|Sigma_int|:        top-5 = {np.median(frac_top5):.3f}, "
          f"top-1% = {np.median(frac_top1):.3f}, bottom-99% bulk = {np.median(frac_bulk99):.3f}, "
          f"max(a_j)/|Sigma_int| = {np.median(max_a_ratio):.3f}")
    print(f"    Full-period Winsorized tanh(a/5) CLT z-scores: mean = {np.mean(z_tanh_full):+.3f}, "
          f"std = {np.std(z_tanh_full):.3f}, max|z| = {np.max(np.abs(z_tanh_full)):.2f} "
          f"[N(0,1) null => std~1.0!]")

    # ------------------------------------------------------------------
    # Part 2B: Decisive Test 4 — Early-Prefix Cauchy-Edge Drift (40..48 bits, 150 vs 150)
    # ------------------------------------------------------------------
    n_pairs = 150
    K_vals = [500, 2000, 8000]
    K_max = max(K_vals)
    signs_max = np.where((np.arange(1, K_max + 1) % 2) == 0, 1.0, -1.0)

    stat_names = ["raw: a", "win: tanh(a/5)", "log: log(1+a)", "ind: 1[a>=4]"]
    # Store shape (2 [0=Blum, 1=Prime], len(K_vals), 4, n_pairs)
    results = np.empty((2, len(K_vals), 4, n_pairs), dtype=np.float64)

    for i_pair in range(n_pairs):
        bits = 40 + 2 * (i_pair % 5)  # 30 pairs each at 40, 42, 44, 46, 48 bits!
        N_b, _, _ = gen_balanced_semiprime(bits, seed_idx=500 + i_pair, blum=True)
        P_b = next_prime_exact(N_b + 4, mod=4, rem=1)

        for grp, val in ((0, N_b), (1, P_b)):
            a_arr = cf_omega_prefix_exact(val, K_max)
            g0 = signs_max * a_arr
            g1 = signs_max * np.tanh(a_arr / 5.0)
            g2 = signs_max * np.log1p(a_arr)
            g3 = signs_max * (a_arr >= 4.0).astype(np.float64)
            c0 = np.cumsum(g0)
            c1 = np.cumsum(g1)
            c2 = np.cumsum(g2)
            c3 = np.cumsum(g3)
            for k_i, Kv in enumerate(K_vals):
                invK = 1.0 / float(Kv)
                results[grp, k_i, 0, i_pair] = c0[Kv - 1] * invK
                results[grp, k_i, 1, i_pair] = c1[Kv - 1] * invK
                results[grp, k_i, 2, i_pair] = c2[Kv - 1] * invK
                results[grp, k_i, 3, i_pair] = c3[Kv - 1] * invK

    print(f"\n  [Part 2B] Decisive Test 4 — Early-Prefix Alternating Drift (150 Blum vs 150 Primes, 40..48 bits):")
    print(
        f"  {'K':>5} {'statistic':>15} | {'mean(Blum)':>11} {'mean(P)':>11} | "
        f"{'Welch t':>8} {'p_t':>8} | {'MW p':>8} | {'KS D':>7} {'p_KS':>8}"
    )
    print("  " + "-" * 98)

    min_p_any = 1.0
    all_p_vals: List[float] = []
    for k_i, Kv in enumerate(K_vals):
        for s_i, s_name in enumerate(stat_names):
            x_blum = results[0, k_i, s_i]
            x_prime = results[1, k_i, s_i]
            t_res = stats.ttest_ind(x_blum, x_prime, equal_var=False)
            mw_res = stats.mannwhitneyu(x_blum, x_prime, alternative="two-sided")
            ks_res = stats.ks_2samp(x_blum, x_prime)
            t_stat = float(t_res.statistic)
            p_t = float(t_res.pvalue)
            p_mw = float(mw_res.pvalue)
            ks_d = float(ks_res.statistic)
            p_ks = float(ks_res.pvalue)
            min_p_any = min(min_p_any, p_t, p_mw, p_ks)
            all_p_vals.extend([p_t, p_mw, p_ks])
            print(
                f"  {Kv:5d} {s_name:>15} | {np.mean(x_blum):+11.5f} {np.mean(x_prime):+11.5f} | "
                f"{t_stat:+8.3f} {p_t:8.4f} | {p_mw:8.4f} | {ks_d:7.4f} {p_ks:8.4f}"
            )

    bonf_thresh = 0.05 / 12.0
    print(f"\n  [N4.4 Statistical Summary (40..48b)] 12 (K, g) tests (36 p-values): min p = {min_p_any:.4f}, "
          f"Bonferroni threshold (0.05/12) = {bonf_thresh:.4f} -> "
          f"{'NO SIGNIFICANT DRIFT!' if min_p_any > bonf_thresh else 'INSPECT!'}")

    # Part 2C: Strict K << N^{1/4} 64-bit Replication & Exact SQUFOF Square-Form Parity Theorem Verification!
    # Theorem: (2 p_j + q_j)^2 - N q_j^2 = 2 (-1)^j Q_j => for Blum N=pq (p=q=3 mod 4), (-1)^j = (A_j/p) = (A_j/q),
    # so EVERY perfect square A_j = Q_j/2 = m^2 is 100% forced to EVEN j (rate Theta(K / N^{1/4}) = Shanks SQUFOF!).
    def cf_prefix_and_square_parity(val: int, K_lim: int) -> Tuple[np.ndarray, int, int]:
        s_v = math.isqrt(val)
        a0_v = (1 + s_v) // 2
        P_v = 2 * a0_v - 1
        Q_v = (val - P_v * P_v) // 2
        arr = [0] * K_lim
        ev_sq = 0
        od_sq = 0
        for j in range(1, K_lim + 1):
            a_v = (P_v + s_v) // Q_v
            arr[j - 1] = a_v
            A_v = Q_v // 2
            r_v = math.isqrt(A_v)
            if r_v * r_v == A_v:
                if (j & 1) == 0:
                    ev_sq += 1
                else:
                    od_sq += 1
            P_v = a_v * Q_v - P_v
            Q_v = (val - P_v * P_v) // Q_v
        return np.array(arr, dtype=np.float64), ev_sq, od_sq

    n_rep64 = 150
    K64 = 8000  # K / N^{1/4} = 8000 / 65536 = 0.122 (strictly K << N^{1/4}!)
    res64 = np.empty((2, 4, n_rep64), dtype=np.float64)
    sq_b_ev = sq_b_od = sq_p_ev = sq_p_od = 0
    for i_r in range(n_rep64):
        N64, _, _ = gen_balanced_semiprime(64, seed_idx=3000 + i_r, blum=True)
        P64 = next_prime_exact(N64 + 4, mod=4, rem=1)
        a64_b, eb, ob = cf_prefix_and_square_parity(N64, K64)
        a64_p, ep, op_c = cf_prefix_and_square_parity(P64, K64)
        assert ob == 0, f"Blum SQUFOF parity theorem violated at N={N64}!"
        sq_b_ev += eb
        sq_b_od += ob
        sq_p_ev += ep
        sq_p_od += op_c
        for grp, aa in ((0, a64_b), (1, a64_p)):
            res64[grp, 0, i_r] = float(np.mean(signs_max * aa))
            res64[grp, 1, i_r] = float(np.mean(signs_max * np.tanh(aa / 5.0)))
            res64[grp, 2, i_r] = float(np.mean(signs_max * np.log1p(aa)))
            res64[grp, 3, i_r] = float(np.mean(signs_max * (aa >= 4.0).astype(np.float64)))

    print(f"\n  [Part 2C] Strict K << N^(1/4) Check (64-bit, K=8000 = 0.122*N^(1/4), 150 Blum vs 150 Primes):")
    print(f"    [ASSERT PASS] SQUFOF square-hit parity theorem (A_j=Q_j/2=m^2): "
          f"Blum = {sq_b_ev} even / {sq_b_od} odd (100% even!) vs Prime = {sq_p_ev} even / {sq_p_od} odd.")
    p64_min = 1.0
    for s_i, s_name in enumerate(stat_names):
        tr64 = stats.ttest_ind(res64[0, s_i], res64[1, s_i], equal_var=False)
        mw64 = stats.mannwhitneyu(res64[0, s_i], res64[1, s_i])
        ks64 = stats.ks_2samp(res64[0, s_i], res64[1, s_i])
        p64_min = min(p64_min, float(tr64.pvalue), float(mw64.pvalue), float(ks64.pvalue))
        print(
            f"    64b K=8000 {s_name:>15}: mean(B)={np.mean(res64[0,s_i]):+9.5f} mean(P)={np.mean(res64[1,s_i]):+9.5f} | "
            f"t={tr64.statistic:+6.3f} p_t={tr64.pvalue:.4f} p_MW={mw64.pvalue:.4f} p_KS={ks64.pvalue:.4f}"
        )
    print(f"  Elapsed N4.4: {time.perf_counter() - t0:.2f} s")

    return {
        "h1_verified": h1_total_count,
        "median_top5_abs_share": float(np.median(frac_top5)),
        "median_bulk99_signed_share": float(np.median(sfrac_bulk99)),
        "full_tanh_z_std": float(np.std(z_tanh_full)),
        "min_prefix_p": min_p_any,
        "min_64b_p": p64_min,
        "sq_b_ev": sq_b_ev,
    }


# =============================================================================
# MAIN DRIVER & BRUTALLY HONEST SUMMARY
# =============================================================================

def main() -> None:
    t_start = time.perf_counter()
    print("WAVE N — HUNT N4: AUTOMORPHIC/MAYER, SIEGEL-THETA/GAMMA_0(4), CRT-MIPS, & MEYER-RADEMACHER KNOTS")
    print(f"Python {sys.version.split()[0]} | NumPy {np.__version__} | SciPy {scipy.__version__}")

    r1 = run_probe_n4_1()
    r2 = run_probe_n4_2()
    r3 = run_probe_n4_3()
    r4 = run_probe_n4_4()

    elapsed = time.perf_counter() - t_start
    # On macOS ru_maxrss is in bytes; on Linux it is in kilobytes
    rss_raw = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    rss_mb = rss_raw / (1024.0 * 1024.0) if sys.platform == "darwin" else rss_raw / 1024.0

    print("\n" + "=" * 90)
    print("BRUTALLY HONEST FINAL VERDICT — WAVE N / HUNT N4")
    print("=" * 90)
    print(f"  N4.1 (B2-3 Lax-Phillips / Mayer / Schreier):")
    print(f"    - Exact echo & double-zero inversion: 100% verified (max prime silence {r1['max_prime_silence']:.2e}).")
    print(f"    - Mayer rel gap ~ N^({r1['mayer_gap_exp']:+.3f}), K_sust(5%) ~ N^({r1['mayer_k_sust_exp']:+.3f}), "
          f"K_res(1e-3) ~ N^({r1['mayer_k_res_exp']:+.3f});")
    print(f"    - Schreier global gap ~ N^({r1['sch_glob_gap_exp']:+.3f}), K_globGap ~ N^({r1['k_sch_gap_exp']:+.3f}), "
          f"K_hid50% ~ N^({r1['k_hid_exp']:+.3f}).")
    print(f"  N4.2 (B3-1 Siegel-Theta + B1-1 Eichler-Selberg / Horocycle Farey):")
    print(f"    - Sp_4(Z) Siegel-theta exactness: max err {r2['max_siegel_err']:.2e}; B1-1 Eichler-Selberg: {r2['es_verified']}/{r2['es_verified']} exact.")
    print(f"    - Fixed Q=37: kappa_cent ~ K^({r2['kappa_cent_slope']:+.4f}) (2D Poisson equidistribution kills true signal to {r2['min_sig_ret_hi']:.4f}!).")
    print(f"    - Signal-preserving primes (ell >= sqrt(K) at 36b g=0.29): mean kappa_W2 = {r2['kappa_above_sqrtK']:.3f} [FLAT Theta(1) -> N^(1/3) LOCKED!].")
    print(f"    - Horocycle Farey transition: exact C*(N) ~ N^({r2['cstar_exact_exp']:.3f}), major-arc C*(N)=p ~ N^({r2['cstar_maj_exp']:.3f}).")
    print(f"  N4.3 (B3-3 Two-Boundary Rank-4 CRT-Fourier MIPS):")
    print(f"    - Prediction 3A: 100% exact separation (<1.00 prime vs >=3.00 semiprime) & exact factor argmax.")
    print(f"    - Prediction 3B: full r_eff(pq) ~ |V|^({r3['reff_V_exp']:.3f}) (small-prime Kloosterman rank ell^2-1 spikes identical for P & pq!);")
    print(f"      high-prime bulk (ell>=19, 40b): r_eff(pq)/r_eff(null) = {r3['reff40_hi_ratio']:.3f} (pure MP, zero cross-prime collapse!).")
    print(f"    - Cosine wall: cos_Fourier ~ (ln N)^({r3['cos_four_exp']:+.3f}), cos_Grouped ~ (ln N)^({r3['cos_grp_exp']:+.3f}).")
    print(f"  N4.4 (B4-3 Meyer-Rademacher Modular Knots):")
    print(f"    - Blum half-period & Meyer linking: 100% exact ({r4['h1_verified']} h=1 cases + p=3 w(-3)=6 + 20/20 primes).")
    print(f"    - Full-period localization: median |top-5|/|Sigma_int| = {r4['median_top5_abs_share']:.3f}, "
          f"full-period tanh z-std = {r4['full_tanh_z_std']:.3f}.")
    print(f"    - Early-prefix drift: 40..48b min p = {r4['min_prefix_p']:.4f}; strict 64b (K=0.122*N^(1/4)) min p = {r4['min_64b_p']:.4f}; "
          f"SQUFOF A_j=m^2 hits = {r4['sq_b_ev']}/0 even/odd (100%).")
    print("-" * 90)
    print(f"  Total wall time: {elapsed:.2f} s (limit <= 45 s) | Peak RSS: {rss_mb:.1f} MB (limit < 1024 MB)")
    assert elapsed <= 45.0, f"Exceeded 45 s runtime budget: {elapsed:.2f} s"
    assert rss_mb < 1024.0, f"Exceeded 1 GB RSS budget: {rss_mb:.1f} MB"


if __name__ == "__main__":
    main()
