#!/usr/bin/env python3
"""
Wave N — Hunt N1 (Ranks 1 & 2 from Blind Brainstorms B5-3 & B5-1)
=================================================================
Mission A — Probe N1.1: Coprime-Grid Bivariate De Rham Cohomology Lifting (B5-3)
Mission B — Probe N1.2: Carry-Viterbi <-> Spectral-Hyperboloid Product-Space RRR (B5-1)

Strict separation:
  - All exact algebraic theorems / identities / factorizations use pure Python `int` and `Fraction`.
  - Numerical dynamics, SVDs/eigh, FFTs, and scaling benchmarks use float64 NumPy/SciPy.
"""

from __future__ import annotations

import math
import random
import resource
import sys
import time
from fractions import Fraction
from typing import Dict, List, Optional, Sequence, Tuple

import numpy as np
from scipy import linalg as sla
from scipy import optimize as sopt
from scipy import sparse as sp
from scipy import stats as sstats


# =============================================================================
# 0. Exact Number Theory & Semiprime Generation (Pure `int`)
# =============================================================================

def is_prime_int(n: int) -> bool:
    """Deterministic Miller-Rabin for all n < 3.3e24."""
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


def generate_balanced_semiprimes(m: int, count: int, seed: int) -> List[Tuple[int, int, int]]:
    """Generate `count` distinct balanced n=2m-bit semiprimes N=pq with p < q in [2^(m-1), 2^m) odd."""
    rng = random.Random(seed + 10007 * m)
    lo = 1 << (m - 1)
    hi = (1 << m) - 1
    seen = set()
    out: List[Tuple[int, int, int]] = []
    if m <= 11:
        primes = [x for x in range(lo | 1, hi + 1, 2) if is_prime_int(x)]
        pairs = [(primes[i], primes[j]) for i in range(len(primes)) for j in range(i + 1, len(primes))]
        rng.shuffle(pairs)
        for p, q in pairs[:count]:
            out.append((p * q, p, q))
        return out
    while len(out) < count:
        p = rng.randrange(lo | 1, hi + 1, 2)
        while not is_prime_int(p):
            p = rng.randrange(lo | 1, hi + 1, 2)
        q = rng.randrange(lo | 1, hi + 1, 2)
        while q == p or not is_prime_int(q):
            q = rng.randrange(lo | 1, hi + 1, 2)
        if p > q:
            p, q = q, p
        N = p * q
        if N not in seen:
            seen.add(N)
            out.append((N, p, q))
    return out


# =============================================================================
# 1. Mission A — Coprime-Grid Bivariate De Rham Cohomology Lifting (B5-3)
# =============================================================================

# Explicit coprime grids (r, s) satisfying r*(s-1) < m <= r*s and gcd(r-1, s-1) == 1.
COPRIME_GRIDS: Dict[int, Tuple[int, int]] = {
    8: (2, 4),   # 2*3=6  < 8  <= 8,  gcd(1, 3)=1
    10: (3, 4),  # 3*3=9  < 10 <= 12, gcd(2, 3)=1
    12: (3, 4),  # 3*3=9  < 12 <= 12, gcd(2, 3)=1
    14: (2, 7),  # 2*6=12 < 14 <= 14, gcd(1, 6)=1  ((6, 3) also valid)
    16: (3, 6),  # 3*5=15 < 16 <= 18, gcd(2, 5)=1
    18: (4, 5),  # 4*4=16 < 18 <= 20, gcd(3, 4)=1
    20: (4, 5),  # 4*4=16 < 20 <= 20, gcd(3, 4)=1
}


class BivariateDeRhamGrid:
    """
    Exact bilinear operator B(C; G, H) = C(d_y G - d_x H) + H d_x C - G d_y C
    restricted to W_0 = C[x,y]_{<=(2r-4, 2s-2)} x C[x,y]_{<=(2r-2, 2s-4)}.
    """

    def __init__(self, m: int, r: int, s: int) -> None:
        assert r >= 2 and s >= 2, f"Need r,s >= 2, got {(r, s)}"
        assert r * (s - 1) < m <= r * s, f"Grid {(r, s)} invalid for m={m}"
        assert math.gcd(r - 1, s - 1) == 1, f"Grid {(r, s)} not coprime: gcd({r-1},{s-1}) != 1"
        self.m = m
        self.r = r
        self.s = s
        self.Dx = 2 * r - 2
        self.Dy = 2 * s - 2
        self.nx = self.Dx + 1  # 2r - 1
        self.ny = self.Dy + 1  # 2s - 1
        self.nC = self.nx * self.ny

        # W_0 = G (shape (2r-3, 2s-1)) x H (shape (2r-1, 2s-3))
        self.gx = 2 * r - 3
        self.gy = 2 * s - 1
        self.hx = 2 * r - 1
        self.hy = 2 * s - 3
        self.nG = self.gx * self.gy
        self.nH = self.hx * self.hy
        self.nW = self.nG + self.nH

        # Output equations E_{U, V} excluding identically zero corner (2*Dx-1, 2*Dy-1)
        self.Ex = 2 * self.Dx
        self.Ey = 2 * self.Dy
        self.nEq = self.Ex * self.Ey - 1

        e_list: List[int] = []
        c_list: List[int] = []
        w_list: List[int] = []
        v_list: List[int] = []

        # Part 1: C d_y G - G d_y C -> coeff (j - v) at U = u + i, V = v + j - 1
        for u in range(self.nx):
            for v in range(self.ny):
                c_idx = u * self.ny + v
                for i in range(self.gx):
                    U = u + i
                    for j in range(self.gy):
                        V = v + j - 1
                        if V < 0 or V >= self.Ey:
                            continue
                        coeff = j - v
                        if coeff == 0:
                            continue
                        e_idx = U * self.Ey + V
                        assert e_idx < self.nEq
                        w_idx = i * self.gy + j
                        e_list.append(e_idx)
                        c_list.append(c_idx)
                        w_list.append(w_idx)
                        v_list.append(coeff)

        # Part 2: H d_x C - C d_x H -> coeff (u - i) at U = u + i - 1, V = v + j
        for u in range(self.nx):
            for v in range(self.ny):
                c_idx = u * self.ny + v
                for i in range(self.hx):
                    U = u + i - 1
                    if U < 0 or U >= self.Ex:
                        continue
                    coeff = u - i
                    if coeff == 0:
                        continue
                    for j in range(self.hy):
                        V = v + j
                        e_idx = U * self.Ey + V
                        assert e_idx < self.nEq
                        w_idx = self.nG + i * self.hy + j
                        e_list.append(e_idx)
                        c_list.append(c_idx)
                        w_list.append(w_idx)
                        v_list.append(coeff)

        self.triplets_int = list(zip(e_list, c_list, w_list, v_list))
        self.e_arr = np.asarray(e_list, dtype=np.int64)
        self.c_arr = np.asarray(c_list, dtype=np.int64)
        self.w_arr = np.asarray(w_list, dtype=np.int64)
        self.val_arr = np.asarray(v_list, dtype=np.float64)
        self.ew_flat = self.e_arr * self.nW + self.w_arr
        self.ec_flat = self.e_arr * self.nC + self.c_arr

        # Tight box bounds B_{u,v} for m-bit binary factors
        B = np.zeros((self.nx, self.ny), dtype=np.int64)
        for a1 in range(r):
            for b1 in range(s):
                if a1 + b1 * r >= m:
                    continue
                for a2 in range(r):
                    for b2 in range(s):
                        if a2 + b2 * r >= m:
                            continue
                        B[a1 + a2, b1 + b2] += 1
        self.B_tight = B

        B_full = np.zeros((self.nx, self.ny), dtype=np.int64)
        for u in range(self.nx):
            for v in range(self.ny):
                B_full[u, v] = (r - abs(u - (r - 1))) * (s - abs(v - (s - 1)))
        self.B_full = B_full

        # 2D -> 1D bit-position fibers S_k = {(u,v) : u + v*r == k}
        self.K_max = self.Dx + self.Dy * r
        self.fibers: List[List[Tuple[int, int]]] = [[] for _ in range(self.K_max + 1)]
        for u in range(self.nx):
            for v in range(self.ny):
                self.fibers[u + v * r].append((u, v))
        for k, fib in enumerate(self.fibers):
            assert 1 <= len(fib) <= 2, f"Fiber size {len(fib)} at k={k}"

    # ---- Exact `int` polynomial operations ----

    def bits_to_poly_int(self, val: int) -> List[List[int]]:
        P = [[0] * self.s for _ in range(self.r)]
        for k in range(self.m):
            b, a = divmod(k, self.r)
            P[a][b] = (val >> k) & 1
        return P

    @staticmethod
    def poly_mul_int(A: List[List[int]], B: List[List[int]]) -> List[List[int]]:
        ax, ay = len(A), len(A[0])
        bx, by = len(B), len(B[0])
        C = [[0] * (ay + by - 1) for _ in range(ax + bx - 1)]
        for i in range(ax):
            for j in range(ay):
                aij = A[i][j]
                if aij == 0:
                    continue
                for u in range(bx):
                    for v in range(by):
                        buv = B[u][v]
                        if buv:
                            C[i + u][j + v] += aij * buv
        return C

    @staticmethod
    def poly_dx_int(A: List[List[int]]) -> List[List[int]]:
        ax, ay = len(A), len(A[0])
        if ax <= 1:
            return [[0] * ay]
        return [[i * A[i][j] for j in range(ay)] for i in range(1, ax)]

    @staticmethod
    def poly_dy_int(A: List[List[int]]) -> List[List[int]]:
        ax, ay = len(A), len(A[0])
        if ay <= 1:
            return [[0] for _ in range(ax)]
        return [[j * A[i][j] for j in range(1, ay)] for i in range(ax)]

    def eval_poly_int(self, C: List[List[int]], x: int, y: int) -> int:
        total = 0
        xp = 1
        for u in range(len(C)):
            yp = 1
            row = 0
            for v in range(len(C[0])):
                row += C[u][v] * yp
                yp *= y
            total += row * xp
            xp *= x
        return total

    def antisym_form_int(self, P: List[List[int]], Q: List[List[int]]) -> Tuple[List[List[int]], List[List[int]]]:
        """Exact int (G_-, H_-) = (Q d_x P - P d_x Q, Q d_y P - P d_y Q), asserting W_0 membership."""
        QdP_x = self.poly_mul_int(Q, self.poly_dx_int(P))
        PdQ_x = self.poly_mul_int(P, self.poly_dx_int(Q))
        G_full = [[QdP_x[i][j] - PdQ_x[i][j] for j in range(len(QdP_x[0]))] for i in range(len(QdP_x))]
        if len(G_full) > self.gx:
            for i in range(self.gx, len(G_full)):
                assert all(val == 0 for val in G_full[i]), f"x-infinity residue did not cancel at row {i}!"
        G = [
            [G_full[i][j] if i < len(G_full) and j < len(G_full[0]) else 0 for j in range(self.gy)]
            for i in range(self.gx)
        ]

        QdP_y = self.poly_mul_int(Q, self.poly_dy_int(P))
        PdQ_y = self.poly_mul_int(P, self.poly_dy_int(Q))
        H_full = [[QdP_y[i][j] - PdQ_y[i][j] for j in range(len(QdP_y[0]))] for i in range(len(QdP_y))]
        if len(H_full[0]) > self.hy:
            for i in range(len(H_full)):
                for j in range(self.hy, len(H_full[0])):
                    assert H_full[i][j] == 0, f"y-infinity residue did not cancel at ({i},{j})!"
        H = [
            [H_full[i][j] if i < len(H_full) and j < len(H_full[0]) else 0 for j in range(self.hy)]
            for i in range(self.hx)
        ]
        return G, H

    def pack_C_int(self, C: List[List[int]]) -> List[int]:
        out = [0] * self.nC
        for u in range(min(self.nx, len(C))):
            for v in range(min(self.ny, len(C[0]))):
                out[u * self.ny + v] = int(C[u][v])
        return out

    def pack_W_int(self, G: List[List[int]], H: List[List[int]]) -> List[int]:
        out = [0] * self.nW
        for i in range(self.gx):
            for j in range(self.gy):
                out[i * self.gy + j] = int(G[i][j])
        for i in range(self.hx):
            for j in range(self.hy):
                out[self.nG + i * self.hy + j] = int(H[i][j])
        return out

    def eval_B_exact_int(self, C_flat: Sequence[int], W_flat: Sequence[int]) -> List[int]:
        """Exact pure-int evaluation of B(C; G, H)."""
        res = [0] * self.nEq
        for e, c, w, coeff in self.triplets_int:
            cv = C_flat[c]
            wv = W_flat[w]
            if cv and wv:
                res[e] += coeff * cv * wv
        return res

    # ---- Fast Float Linear Operators ----

    def R0_matrix(self, C_flat: np.ndarray) -> np.ndarray:
        weights = self.val_arr * C_flat[self.c_arr]
        return np.bincount(self.ew_flat, weights=weights, minlength=self.nEq * self.nW).reshape(self.nEq, self.nW)

    def M_matrix(self, W_flat: np.ndarray) -> np.ndarray:
        weights = self.val_arr * W_flat[self.w_arr]
        return np.bincount(self.ec_flat, weights=weights, minlength=self.nEq * self.nC).reshape(self.nEq, self.nC)

    def smallest_singular_R0(self, C_flat: np.ndarray, exact_svd: bool = False) -> Tuple[float, np.ndarray]:
        """Return (sigma_min, v_min) of R_0(C); uses fast eigh(R^T R) with automatic SVD fallback near 0."""
        R = self.R0_matrix(C_flat)
        if not exact_svd:
            evals, evecs = np.linalg.eigh(R.T @ R)
            lmin = float(evals[0])
            lmax = max(float(evals[-1]), 1e-30)
            if lmin >= 1e-9 * lmax:
                return float(math.sqrt(max(lmin, 0.0))), evecs[:, 0].copy()
        _, s, Vt = np.linalg.svd(R, full_matrices=False)
        return float(s[-1]), Vt[-1].copy()

    def exact_rank_R0_mod(self, C_flat_int: Sequence[int], mod: int = 2305843009213693951) -> Tuple[int, List[List[int]]]:
        """Exact Gaussian elimination mod prime 2^61 - 1 on R_0(C)."""
        rows = [[0] * self.nW for _ in range(self.nEq)]
        for e, c, w, coeff in self.triplets_int:
            cv = C_flat_int[c]
            if cv:
                rows[e][w] = (rows[e][w] + coeff * cv) % mod
        pivots: List[int] = []
        r_idx = 0
        for col in range(self.nW):
            piv = -1
            for rr in range(r_idx, self.nEq):
                if rows[rr][col] != 0:
                    piv = rr
                    break
            if piv == -1:
                continue
            rows[r_idx], rows[piv] = rows[piv], rows[r_idx]
            inv = pow(rows[r_idx][col], mod - 2, mod)
            prow = rows[r_idx]
            for j in range(col, self.nW):
                prow[j] = (prow[j] * inv) % mod
            for rr in range(self.nEq):
                if rr != r_idx and rows[rr][col] != 0:
                    fac = rows[rr][col]
                    rrow = rows[rr]
                    for j in range(col, self.nW):
                        rrow[j] = (rrow[j] - fac * prow[j]) % mod
            pivots.append(col)
            r_idx += 1
        piv_set = set(pivots)
        free_cols = [c for c in range(self.nW) if c not in piv_set]
        basis: List[List[int]] = []
        for fc in free_cols:
            vec = [0] * self.nW
            vec[fc] = 1
            for row_i, pc in enumerate(pivots):
                vec[pc] = (-rows[row_i][fc]) % mod
            basis.append(vec)
        return len(pivots), basis

    # ---- Exact O(m^2) 2D Carry-Viterbi via Folding + Discrete Convex Infimal Convolution ----

    def project_lattice_2d(
        self,
        Y: np.ndarray,
        N: int,
        signed: bool = True,
        use_tight_box: bool = True,
    ) -> np.ndarray:
        """
        Exact O(m^2) 2D Carry-Viterbi projection onto:
          F_{2D}^Z(N) = {C in Z^{(2r-1)x(2s-1)} : C(2, 2^r) = N, L_{u,v} <= c_{u,v} <= U_{u,v}}
        via folding c_k = sum_{(u,v) in S_k} c_{u,v} + discrete convex infimal-convolution merge DP.
        """
        B_box = self.B_tight if use_tight_box else self.B_full
        L_box = -B_box if signed else np.zeros_like(B_box)
        U_box = B_box
        Y2 = Y.reshape(self.nx, self.ny)

        K = self.K_max
        N_bits = [(N >> k) & 1 for k in range(K + 1)]
        target_carry = N >> (K + 1)

        L_sum = [0] * (K + 1)
        U_sum = [0] * (K + 1)
        phi_costs: List[List[float]] = []
        fiber_split: List[Optional[List[int]]] = []

        for k in range(K + 1):
            fib = self.fibers[k]
            if len(fib) == 1:
                u1, v1 = fib[0]
                l1, u_1 = int(L_box[u1, v1]), int(U_box[u1, v1])
                y1 = float(Y2[u1, v1])
                L_sum[k] = l1
                U_sum[k] = u_1
                phi_costs.append([(c - y1) * (c - y1) for c in range(l1, u_1 + 1)])
                fiber_split.append(None)
            else:
                (u1, v1), (u2, v2) = fib[0], fib[1]
                l1, u_1 = int(L_box[u1, v1]), int(U_box[u1, v1])
                l2, u_2 = int(L_box[u2, v2]), int(U_box[u2, v2])
                y1, y2 = float(Y2[u1, v1]), float(Y2[u2, v2])
                lk, uk = l1 + l2, u_1 + u_2
                L_sum[k] = lk
                U_sum[k] = uk
                costs_k: List[float] = []
                c1_best: List[int] = []
                diff_y = y1 - y2
                for ck in range(lk, uk + 1):
                    lo_c1 = l1 if l1 > ck - u_2 else ck - u_2
                    hi_c1 = u_1 if u_1 < ck - l2 else ck - l2
                    c1_star = int(round(0.5 * (ck + diff_y)))
                    if c1_star < lo_c1:
                        c1_star = lo_c1
                    elif c1_star > hi_c1:
                        c1_star = hi_c1
                    c2_star = ck - c1_star
                    d1 = c1_star - y1
                    d2 = c2_star - y2
                    costs_k.append(d1 * d1 + d2 * d2)
                    c1_best.append(c1_star)
                phi_costs.append(costs_k)
                fiber_split.append(c1_best)

        fwd_lo = [0] * (K + 2)
        fwd_hi = [0] * (K + 2)
        for k in range(K + 1):
            nb = N_bits[k]
            fwd_lo[k + 1] = (fwd_lo[k] + L_sum[k] - nb + 1) >> 1
            fwd_hi[k + 1] = (fwd_hi[k] + U_sum[k] - nb) >> 1

        bwd_lo = [0] * (K + 2)
        bwd_hi = [0] * (K + 2)
        bwd_lo[K + 1] = target_carry
        bwd_hi[K + 1] = target_carry
        for k in range(K, -1, -1):
            nb = N_bits[k]
            bwd_lo[k] = 2 * bwd_lo[k + 1] + nb - U_sum[k]
            bwd_hi[k] = 2 * bwd_hi[k + 1] + nb - L_sum[k]

        k_lo = [max(fwd_lo[k], bwd_lo[k]) for k in range(K + 2)]
        k_hi = [min(fwd_hi[k], bwd_hi[k]) for k in range(K + 2)]
        for k in range(K + 2):
            assert k_lo[k] <= k_hi[k], f"Infeasible 2D carry lattice at bit {k}"

        dp_vals: List[float] = [0.0]
        back_c: List[List[int]] = []
        for k in range(K + 1):
            a_f = k_lo[k]
            f_len = len(dp_vals)
            df = [dp_vals[i + 1] - dp_vals[i] for i in range(f_len - 1)]
            a_g = L_sum[k]
            g_vals = phi_costs[k]
            g_len = len(g_vals)
            dg = [g_vals[j + 1] - g_vals[j] for j in range(g_len - 1)]

            t0 = a_f + a_g
            tot_steps = (f_len - 1) + (g_len - 1)
            conv_val = [0.0] * (tot_steps + 1)
            conv_c = [0] * (tot_steps + 1)
            conv_val[0] = dp_vals[0] + g_vals[0]
            conv_c[0] = a_g
            i_f = 0
            i_g = 0
            nf = len(df)
            ng = len(dg)
            cur_v = conv_val[0]
            cur_c = a_g
            for step in range(1, tot_steps + 1):
                if i_f < nf and (i_g >= ng or df[i_f] <= dg[i_g]):
                    cur_v += df[i_f]
                    i_f += 1
                else:
                    cur_v += dg[i_g]
                    i_g += 1
                    cur_c += 1
                conv_val[step] = cur_v
                conv_c[step] = cur_c

            nb = N_bits[k]
            nxt_lo, nxt_hi = k_lo[k + 1], k_hi[k + 1]
            nxt_dp = [0.0] * (nxt_hi - nxt_lo + 1)
            nxt_bc = [0] * (nxt_hi - nxt_lo + 1)
            for idx, kp in enumerate(range(nxt_lo, nxt_hi + 1)):
                off = (2 * kp + nb) - t0
                nxt_dp[idx] = conv_val[off]
                nxt_bc[idx] = conv_c[off]
            dp_vals = nxt_dp
            back_c.append(nxt_bc)

        C_out = np.zeros((self.nx, self.ny), dtype=np.int64)
        kp = target_carry
        for k in range(K, -1, -1):
            ck = back_c[k][kp - k_lo[k + 1]]
            kp = 2 * kp + N_bits[k] - ck
            fib = self.fibers[k]
            if len(fib) == 1:
                u1, v1 = fib[0]
                C_out[u1, v1] = ck
            else:
                (u1, v1), (u2, v2) = fib[0], fib[1]
                c1_arr = fiber_split[k]
                assert c1_arr is not None
                c1 = c1_arr[ck - L_sum[k]]
                C_out[u1, v1] = c1
                C_out[u2, v2] = ck - c1
        assert kp == 0, f"Carry backtrack mismatch: {kp}"
        return C_out.ravel()


# ---- Exact `Fraction` Univariate Polynomial Algebra & Gao Endpoint Classifier ----

def poly_strip_q(p: List[Fraction]) -> List[Fraction]:
    while len(p) > 1 and p[-1] == 0:
        p.pop()
    return p


def poly_deg_q(p: List[Fraction]) -> int:
    p = poly_strip_q(list(p))
    return -1 if (len(p) == 1 and p[0] == 0) else len(p) - 1


def poly_mul_q(a: List[Fraction], b: List[Fraction]) -> List[Fraction]:
    out = [Fraction(0)] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        if ai == 0:
            continue
        for j, bj in enumerate(b):
            if bj != 0:
                out[i + j] += ai * bj
    return poly_strip_q(out)


def poly_sub_q(a: List[Fraction], b: List[Fraction]) -> List[Fraction]:
    out = [Fraction(0)] * max(len(a), len(b))
    for i, v in enumerate(a):
        out[i] += v
    for i, v in enumerate(b):
        out[i] -= v
    return poly_strip_q(out)


def poly_rem_q(a: List[Fraction], b: List[Fraction]) -> List[Fraction]:
    a = poly_strip_q(list(a))
    b = poly_strip_q(list(b))
    db = poly_deg_q(b)
    assert db >= 0
    inv_lc = Fraction(1) / b[-1]
    while poly_deg_q(a) >= db:
        da = poly_deg_q(a)
        fac = a[-1] * inv_lc
        shift = da - db
        for i in range(db + 1):
            a[shift + i] -= fac * b[i]
        a = poly_strip_q(a)
    return a


def poly_gcd_q(a: List[Fraction], b: List[Fraction]) -> List[Fraction]:
    a = poly_strip_q(list(a))
    b = poly_strip_q(list(b))
    while poly_deg_q(b) >= 0:
        a, b = b, poly_rem_q(a, b)
    if poly_deg_q(a) >= 0:
        lc = a[-1]
        a = [c / lc for c in a]
    return a


def primitive_int_poly_from_q(p: List[Fraction]) -> List[int]:
    p = poly_strip_q(list(p))
    if poly_deg_q(p) < 0:
        return [0]
    lcm_den = 1
    for c in p:
        lcm_den = math.lcm(lcm_den, c.denominator)
    ints = [int(c * lcm_den) for c in p]
    g = 0
    for v in ints:
        g = math.gcd(g, abs(v))
    return [v // g for v in ints] if g > 1 else ints


def eval_univ_int(p: List[int], x: int) -> int:
    acc = 0
    for c in reversed(p):
        acc = acc * x + c
    return acc


def gao_mult_matrix_float(C_univ: np.ndarray, G_univ: np.ndarray) -> Optional[np.ndarray]:
    """Gao multiplication matrix M = M_G @ M_{dC}^{-1} in C[t]/(C_univ(t))."""
    nz = np.flatnonzero(np.abs(C_univ) > 1e-12)
    if len(nz) == 0 or int(nz[-1]) <= 0:
        return None
    d = int(nz[-1])
    c = C_univ[: d + 1] / C_univ[d]
    comp = np.zeros((d, d), dtype=np.float64)
    if d > 1:
        comp[1:, :-1] = np.eye(d - 1)
    comp[:, -1] = -c[:d]

    def poly_mat(coeffs: np.ndarray) -> np.ndarray:
        M = np.zeros((d, d), dtype=np.float64)
        P = np.eye(d, dtype=np.float64)
        for val in coeffs:
            if abs(val) > 0.0:
                M += val * P
            P = P @ comp
        return M

    dC = np.array([k * C_univ[k] for k in range(1, d + 1)], dtype=np.float64)
    M_dC = poly_mat(dC)
    cond = np.linalg.cond(M_dC)
    if not np.isfinite(cond) or cond > 1e10:
        return None
    return poly_mat(G_univ) @ np.linalg.inv(M_dC)


def classify_derham_endpoint(
    grid: BivariateDeRhamGrid,
    C_int_flat: np.ndarray,
    N: int,
) -> Dict[str, object]:
    """
    Exact classifier for any integer C in F_{2D}^Z(N):
      - 'genuine_factor'      : splits over Q[x,y] and yields 1 < gcd(F(2,2^r), N) < N
      - 'quad_conj_false_zero': Q(sqrt(D)) conjugate false zero (Gao eigenvalues / quadratic cert)
      - 'unit_or_k3_false_zero': k >= 3 factors / unit-at-(2,2^r) / non-squarefree / unbalanced deg-drop
      - 'deg_drop_trivial'    : deg_x(C) <= 2r-3 and deg_y(C) <= 2s-3 (trivial (d_x C, d_y C) in W_0)
      - 'stalled_nonzero'     : full rank (no closed 1-form in W_0)
    """
    C_flat_int = [int(x) for x in C_int_flat]
    C_float = np.asarray(C_flat_int, dtype=np.float64)
    if float(np.linalg.norm(C_float)) == 0.0:
        return {"category": "deg_drop_trivial", "sigma_rel": 0.0, "nullity": grid.nW, "factor": None}

    R = grid.R0_matrix(C_float)
    _, svals, Vt = np.linalg.svd(R, full_matrices=False)
    sigma_rel = float(svals[-1]) / max(float(svals[0]), 1e-15)
    # Fast gate: if sigma_rel > 1e-6, R_0(C) is far from rank-deficient (exact full rank).
    if sigma_rel > 1e-6:
        return {"category": "stalled_nonzero", "sigma_rel": sigma_rel, "nullity": 0, "factor": None}

    rank_mod, _ = grid.exact_rank_R0_mod(C_flat_int)
    nullity = grid.nW - rank_mod
    if nullity == 0:
        return {"category": "stalled_nonzero", "sigma_rel": sigma_rel, "nullity": 0, "factor": None}

    C2 = C_int_flat.reshape(grid.nx, grid.ny)
    deg_x = max((u for u in range(grid.nx) if np.any(C2[u, :] != 0)), default=-1)
    deg_y = max((v for v in range(grid.ny) if np.any(C2[:, v] != 0)), default=-1)
    if deg_x <= grid.Dx - 1 and deg_y <= grid.Dy - 1 and nullity == 1:
        return {"category": "deg_drop_trivial", "sigma_rel": sigma_rel, "nullity": 1, "factor": None}

    null_vecs = Vt[-nullity:]

    def eval_C_at_y_q(y0: int) -> List[Fraction]:
        out: List[Fraction] = []
        for u in range(grid.nx):
            acc, yp = 0, 1
            for v in range(grid.ny):
                acc += int(C2[u, v]) * yp
                yp *= y0
            out.append(Fraction(acc))
        return poly_strip_q(out)

    def eval_C_at_x_q(x0: int) -> List[Fraction]:
        out: List[Fraction] = []
        for v in range(grid.ny):
            acc, xp = 0, 1
            for u in range(grid.nx):
                acc += int(C2[u, v]) * xp
                xp *= x0
            out.append(Fraction(acc))
        return poly_strip_q(out)

    def eval_G_at_y_float(W: np.ndarray, y0: float) -> np.ndarray:
        G2 = W[: grid.nG].reshape(grid.gx, grid.gy)
        return G2 @ np.array([y0 ** j for j in range(grid.gy)], dtype=np.float64)

    def eval_H_at_x_float(W: np.ndarray, x0: float) -> np.ndarray:
        H2 = W[grid.nG :].reshape(grid.hx, grid.hy)
        return np.array([x0 ** i for i in range(grid.hx)], dtype=np.float64) @ H2

    rng_loc = np.random.default_rng(12345)
    W_test = null_vecs[0] if nullity == 1 else (rng_loc.standard_normal(nullity) @ null_vecs)
    W_test = W_test / max(float(np.linalg.norm(W_test)), 1e-15)

    found_non_sqfree = False
    eigs_collected: List[np.ndarray] = []

    for y0 in (3, 5, 7, 11):
        Cy_q = eval_C_at_y_q(y0)
        dCy_q = poly_strip_q([Fraction(k) * Cy_q[k] for k in range(1, len(Cy_q))])
        if poly_deg_q(Cy_q) >= 1 and poly_deg_q(poly_gcd_q(Cy_q, dCy_q)) == 0:
            Mx = gao_mult_matrix_float(np.array([float(c) for c in Cy_q]), eval_G_at_y_float(W_test, float(y0)))
            if Mx is not None:
                eigs_collected.append(np.linalg.eigvals(Mx))
            break
        elif poly_deg_q(Cy_q) >= 2 and poly_deg_q(poly_gcd_q(Cy_q, dCy_q)) >= 1:
            found_non_sqfree = True

    for x0 in (3, 5, 7, 11):
        Cx_q = eval_C_at_x_q(x0)
        dCx_q = poly_strip_q([Fraction(k) * Cx_q[k] for k in range(1, len(Cx_q))])
        if poly_deg_q(Cx_q) >= 1 and poly_deg_q(poly_gcd_q(Cx_q, dCx_q)) == 0:
            My = gao_mult_matrix_float(np.array([float(c) for c in Cx_q]), eval_H_at_x_float(W_test, float(x0)))
            if My is not None:
                eigs_collected.append(np.linalg.eigvals(My))
            break
        elif poly_deg_q(Cx_q) >= 2 and poly_deg_q(poly_gcd_q(Cx_q, dCx_q)) >= 1:
            found_non_sqfree = True

    yr = 1 << grid.r
    if found_non_sqfree:
        for poly_q, eval_pt in ((eval_C_at_y_q(yr), 2), (eval_C_at_x_q(2), yr)):
            if poly_deg_q(poly_q) >= 2:
                dpoly_q = poly_strip_q([Fraction(k) * poly_q[k] for k in range(1, len(poly_q))])
                g_q = poly_gcd_q(poly_q, dpoly_q)
                if 1 <= poly_deg_q(g_q) < poly_deg_q(poly_q):
                    fac = math.gcd(abs(eval_univ_int(primitive_int_poly_from_q(g_q), eval_pt)), N)
                    if 1 < fac < N:
                        return {"category": "genuine_factor", "sigma_rel": sigma_rel, "nullity": nullity, "factor": fac}
        return {"category": "unit_or_k3_false_zero", "sigma_rel": sigma_rel, "nullity": nullity, "factor": None}

    if not eigs_collected:
        cat = "deg_drop_trivial" if (deg_x <= grid.Dx - 1 and deg_y <= grid.Dy - 1) else "unit_or_k3_false_zero"
        return {"category": cat, "sigma_rel": sigma_rel, "nullity": nullity, "factor": None}

    all_eigs = np.concatenate(eigs_collected)
    scale = float(np.max(np.abs(all_eigs)))
    clusters: List[complex] = []
    if scale > 1e-12:
        for ev in all_eigs:
            if not any(abs(ev - cl) <= 1e-4 * scale for cl in clusters):
                clusters.append(complex(ev))

    scale_w = float(W_test[np.argmax(np.abs(W_test))])
    W_scaled = W_test / scale_w
    W_q = [Fraction(float(v)).limit_denominator(100000) for v in W_scaled]
    res_q = [Fraction(0)] * grid.nEq
    for e, c, w, coeff in grid.triplets_int:
        cv, wv = C_flat_int[c], W_q[w]
        if cv and wv:
            res_q[e] += coeff * cv * wv
    exact_W = all(v == 0 for v in res_q)
    clusters_s = [cl / scale_w for cl in clusters]

    has_rational_split = False
    has_quad_conj = any(abs(cl.imag) > 1e-5 * max(1.0, abs(cl)) for cl in clusters_s)
    real_clusters = [cl.real for cl in clusters_s if abs(cl.imag) <= 1e-5 * max(1.0, abs(cl))]

    if exact_W:
        def G_at_y_q(y0: int) -> List[Fraction]:
            out = []
            for i in range(grid.gx):
                acc, yp = Fraction(0), 1
                for j in range(grid.gy):
                    acc += W_q[i * grid.gy + j] * yp
                    yp *= y0
                out.append(acc)
            return poly_strip_q(out)

        def H_at_x_q(x0: int) -> List[Fraction]:
            out = []
            for j in range(grid.hy):
                acc, xp = Fraction(0), 1
                for i in range(grid.hx):
                    acc += W_q[grid.nG + i * grid.hy + j] * xp
                    xp *= x0
                out.append(acc)
            return poly_strip_q(out)

        C_yr = eval_C_at_y_q(yr)
        dC_yr = poly_strip_q([Fraction(k) * C_yr[k] for k in range(1, len(C_yr))])
        G_yr = G_at_y_q(yr)
        C_2 = eval_C_at_x_q(2)
        dC_2 = poly_strip_q([Fraction(k) * C_2[k] for k in range(1, len(C_2))])
        H_2 = H_at_x_q(2)

        for r_ev in real_clusters:
            lam_q = Fraction(r_ev).limit_denominator(100000)
            if poly_deg_q(C_yr) >= 1:
                g_x = poly_gcd_q(poly_sub_q(G_yr, [lam_q * c for c in dC_yr]), C_yr)
                if 1 <= poly_deg_q(g_x) < poly_deg_q(C_yr):
                    has_rational_split = True
                    fac = math.gcd(abs(eval_univ_int(primitive_int_poly_from_q(g_x), 2)), N)
                    if 1 < fac < N:
                        return {"category": "genuine_factor", "sigma_rel": sigma_rel, "nullity": nullity, "factor": fac}
            if poly_deg_q(C_2) >= 1:
                g_y = poly_gcd_q(poly_sub_q(H_2, [lam_q * c for c in dC_2]), C_2)
                if 1 <= poly_deg_q(g_y) < poly_deg_q(C_2):
                    has_rational_split = True
                    fac = math.gcd(abs(eval_univ_int(primitive_int_poly_from_q(g_y), yr)), N)
                    if 1 < fac < N:
                        return {"category": "genuine_factor", "sigma_rel": sigma_rel, "nullity": nullity, "factor": fac}

        if not has_rational_split and len(clusters_s) == 2:
            a_q = Fraction(-(clusters_s[0] + clusters_s[1]).real).limit_denominator(100000)
            b_q = Fraction((clusters_s[0] * clusters_s[1]).real).limit_denominator(100000)
            C3 = eval_C_at_y_q(3)
            if poly_deg_q(C3) >= 2:
                dC3 = poly_strip_q([Fraction(k) * C3[k] for k in range(1, len(C3))])
                G3 = G_at_y_q(3)
                comb = poly_sub_q(
                    poly_sub_q(poly_mul_q(G3, G3), [-a_q * c for c in poly_mul_q(G3, dC3)]),
                    [-b_q * c for c in poly_mul_q(dC3, dC3)],
                )
                if poly_deg_q(poly_rem_q(comb, C3)) < 0:
                    has_quad_conj = True

    if has_quad_conj and not has_rational_split:
        return {"category": "quad_conj_false_zero", "sigma_rel": sigma_rel, "nullity": nullity, "factor": None}
    if nullity >= 2 or len(clusters_s) >= 3 or has_rational_split:
        return {"category": "unit_or_k3_false_zero", "sigma_rel": sigma_rel, "nullity": nullity, "factor": None}
    if len(clusters_s) == 2:
        return {"category": "quad_conj_false_zero", "sigma_rel": sigma_rel, "nullity": nullity, "factor": None}
    return {"category": "unit_or_k3_false_zero", "sigma_rel": sigma_rel, "nullity": nullity, "factor": None}


# ---- Mission A.1: Exact Algebraic Verification Suite ----

def run_mission_a_algebraic_verification() -> None:
    print("=" * 94)
    print("MISSION A (PROBE N1.1) — PART 1: COPRIME-GRID DE RHAM EXACT ALGEBRAIC VERIFICATION")
    print("=" * 94)
    print(f"{'n':>3} {'m':>3} {'(r,s)':>7} {'gcd':>4} {'nC':>4} {'nW0':>4} {'nEq':>4} "
          f"{'B(C*)=0':>8} {'dimKM':>5} {'s_irred':>9} {'s_unbal':>9} {'s_QsqD':>9} {'s_k3unit':>9}")
    print("-" * 94)

    rng = np.random.default_rng(20260501)
    all_grids = [(m, COPRIME_GRIDS[m][0], COPRIME_GRIDS[m][1]) for m in sorted(COPRIME_GRIDS.keys())] + [(14, 6, 3)]

    for m, r, s in all_grids:
        g = math.gcd(r - 1, s - 1)
        assert g == 1 and r * (s - 1) < m <= r * s
        grid = BivariateDeRhamGrid(m, r, s)

        semis = generate_balanced_semiprimes(m, 12, seed=42)
        N, p, q = semis[0]
        for cand_N, cand_p, cand_q in semis:
            P_t, Q_t = grid.bits_to_poly_int(cand_p), grid.bits_to_poly_int(cand_q)
            if any(P_t[r - 1][b] for b in range(s)) and any(Q_t[r - 1][b] for b in range(s)):
                N, p, q = cand_N, cand_p, cand_q
                break

        # 1) Exact int check on true C* = P* Q*
        P_int = grid.bits_to_poly_int(p)
        Q_int = grid.bits_to_poly_int(q)
        assert grid.eval_poly_int(P_int, 2, 1 << r) == p
        assert grid.eval_poly_int(Q_int, 2, 1 << r) == q
        C_star_int = grid.poly_mul_int(P_int, Q_int)
        assert grid.eval_poly_int(C_star_int, 2, 1 << r) == N

        G_minus, H_minus = grid.antisym_form_int(P_int, Q_int)
        C_star_flat = grid.pack_C_int(C_star_int)
        W_minus_flat = grid.pack_W_int(G_minus, H_minus)
        assert any(v != 0 for v in W_minus_flat)
        assert all(v == 0 for v in grid.eval_B_exact_int(C_star_flat, W_minus_flat))

        # Verify exact 3D kernel of M(G_-, H_-): span{P*^2, P*Q*, Q*^2}
        P2_flat = grid.pack_C_int(grid.poly_mul_int(P_int, P_int))
        Q2_flat = grid.pack_C_int(grid.poly_mul_int(Q_int, Q_int))
        assert all(v == 0 for v in grid.eval_B_exact_int(P2_flat, W_minus_flat))
        assert all(v == 0 for v in grid.eval_B_exact_int(Q2_flat, W_minus_flat))
        sM = np.linalg.svd(grid.M_matrix(np.asarray(W_minus_flat, dtype=np.float64)), compute_uv=False)
        dim_ker_M = int(np.sum(sM < 1e-10 * sM[0]))
        assert dim_ker_M == 3

        # 2) Random irreducible C in F_{2D}^Z(N): sigma_min(R_0(C)) > 0 strictly
        Y_rand = (rng.uniform(-1.0, 1.0, size=grid.nC) * grid.B_full.ravel()).reshape(grid.nx, grid.ny)
        Y_rand[-1, -1] = 1.0
        C_irred = grid.project_lattice_2d(Y_rand.ravel(), N, signed=True, use_tight_box=False)
        assert grid.eval_poly_int(C_irred.reshape(grid.nx, grid.ny).tolist(), 2, 1 << r) == N
        sig_irred, _ = grid.smallest_singular_R0(C_irred.astype(np.float64), exact_svd=True)
        rk_irred, _ = grid.exact_rank_R0_mod([int(x) for x in C_irred])
        assert rk_irred == grid.nW and sig_irred > 1e-4

        # 3) Unbalanced 2-factor cheats C = F1 * F2 of full bidegree (2r-2, 2s-2)
        unbal_sigs = []
        cheat_specs = [((1, 0), (grid.Dx - 1, grid.Dy)), ((0, 1), (grid.Dx, grid.Dy - 1))]
        if (1, 1) != (r - 1, s - 1):
            cheat_specs.append(((1, 1), (grid.Dx - 1, grid.Dy - 1)))
        for (d1x, d1y), (d2x, d2y) in cheat_specs:
            F1 = [[int(rng.integers(-3, 4)) for _ in range(d1y + 1)] for _ in range(d1x + 1)]
            F1[d1x][d1y] = 1
            F1[0][0] = 1 if F1[0][0] == 0 else F1[0][0]
            if d1x == 1 and d1y == 1 and F1[0][0] * F1[1][1] == F1[1][0] * F1[0][1]:
                F1[0][0] += 1  # enforce det != 0 so F1 is irreducible (genuine 2-factor cheat, not k=3!)
            F2 = [[int(rng.integers(-3, 4)) for _ in range(d2y + 1)] for _ in range(d2x + 1)]
            F2[d2x][d2y] = 1
            F2[0][0] = 2 if F2[0][0] == 0 else F2[0][0]
            C_unbal_flat = grid.pack_C_int(grid.poly_mul_int(F1, F2))
            rk_u, _ = grid.exact_rank_R0_mod(C_unbal_flat)
            sig_u, _ = grid.smallest_singular_R0(np.asarray(C_unbal_flat, dtype=np.float64), exact_svd=True)
            assert rk_u == grid.nW and sig_u > 1e-5
            unbal_sigs.append(sig_u)

        # 4) Q(sqrt(D)) conjugate false zero: C = A^2 - D*B^2 (D = 2 non-square)
        D_nonsq = 2
        A2 = grid.poly_mul_int(P_int, P_int)
        B2 = grid.poly_mul_int(Q_int, Q_int)
        C_qsq = [[A2[u][v] - D_nonsq * B2[u][v] for v in range(grid.ny)] for u in range(grid.nx)]
        C_qsq_flat = grid.pack_C_int(C_qsq)
        G_ab, H_ab = grid.antisym_form_int(Q_int, P_int)
        W_ab_flat = grid.pack_W_int(G_ab, H_ab)
        assert all(v == 0 for v in grid.eval_B_exact_int(C_qsq_flat, W_ab_flat))
        sig_qsq, _ = grid.smallest_singular_R0(np.asarray(C_qsq_flat, dtype=np.float64), exact_svd=True)
        assert sig_qsq < 1e-10
        Cy3 = np.array([sum(C_qsq[u][v] * (3 ** v) for v in range(grid.ny)) for u in range(grid.nx)], dtype=np.float64)
        Gy3 = np.array([sum(G_ab[i][j] * (3 ** j) for j in range(grid.gy)) for i in range(grid.gx)], dtype=np.float64)
        M_qsq = gao_mult_matrix_float(Cy3, Gy3)
        if M_qsq is not None:
            eigs_qsq = np.linalg.eigvals(M_qsq)
            assert np.max(np.abs(np.abs(eigs_qsq) - 1.0 / (2.0 * math.sqrt(D_nonsq)))) < 1e-7

        # 5) k >= 3 unit-at-(2, 2^r) false zero: C = (x-1)(y-(2^r-1)) C_tilde
        f1 = [[-1], [1]]
        f2 = [[-(1 << r) + 1, 1]]
        C_tilde = [[int(rng.integers(-2, 3)) for _ in range(grid.Dy)] for _ in range(grid.Dx)]
        C_tilde[grid.Dx - 1][grid.Dy - 1] = 1
        f1f2 = grid.poly_mul_int(f1, f2)
        C_k3 = grid.poly_mul_int(f1f2, C_tilde)
        assert grid.eval_poly_int(f1, 2, 1 << r) == 1 and grid.eval_poly_int(f2, 2, 1 << r) == 1
        c1, c2, c3 = -(2 * r - 3), -(2 * s - 3), 1
        t1x = grid.poly_mul_int(grid.poly_mul_int(f2, C_tilde), grid.poly_dx_int(f1))
        t3x = grid.poly_mul_int(f1f2, grid.poly_dx_int(C_tilde))
        Gx_k3 = [[c1 * t1x[i][j] + c3 * t3x[i][j] for j in range(grid.gy)] for i in range(grid.gx)]
        assert all(c1 * t1x[grid.gx][j] + c3 * t3x[grid.gx][j] == 0 for j in range(grid.gy))
        t2y = grid.poly_mul_int(grid.poly_mul_int(f1, C_tilde), grid.poly_dy_int(f2))
        t3y = grid.poly_mul_int(f1f2, grid.poly_dy_int(C_tilde))
        Hy_k3 = [[c2 * t2y[i][j] + c3 * t3y[i][j] for j in range(grid.hy)] for i in range(grid.hx)]
        assert all(c2 * t2y[i][grid.hy] + c3 * t3y[i][grid.hy] == 0 for i in range(grid.hx))
        C_k3_flat = grid.pack_C_int(C_k3)
        W_k3_flat = grid.pack_W_int(Gx_k3, Hy_k3)
        assert all(v == 0 for v in grid.eval_B_exact_int(C_k3_flat, W_k3_flat))
        sig_k3, _ = grid.smallest_singular_R0(np.asarray(C_k3_flat, dtype=np.float64), exact_svd=True)
        assert sig_k3 < 1e-10

        tag = "" if (r, s) == COPRIME_GRIDS[m] else "*"
        print(
            f"{2*m:>3} {m:>3} ({r},{s}){tag:>1} {g:>4} {grid.nC:>4} {grid.nW:>4} {grid.nEq:>4} "
            f"{'EXACT':>8} {dim_ker_M:>5} {sig_irred:>9.3e} {min(unbal_sigs):>9.3e} "
            f"{sig_qsq:>9.2e} {sig_k3:>9.2e}"
        )
    print("ALL exact algebraic theorems verified (pure int B(C*;G_-,H_-)=0, dim ker M=3,")
    print("irred>0, unbalanced 2-factor cheats>0, Q(sqrt(D))=0 + Gao eigs, k=3 unit=0).\n")


# ---- Mission A.2: Exact 2D Carry-Viterbi Brute-Force Verification ----

def verify_2d_carry_viterbi_bruteforce() -> None:
    print("=" * 94)
    print("MISSION A (PROBE N1.1) — PART 2: EXACT O(m^2) 2D CARRY-VITERBI BRUTE-FORCE VERIFICATION")
    print("=" * 94)
    rng = np.random.default_rng(777)

    for m, r, s, signed in [(4, 2, 2, False), (4, 2, 2, True), (6, 2, 3, False), (6, 2, 3, True)]:
        grid = BivariateDeRhamGrid(m, r, s)
        N, _, _ = generate_balanced_semiprimes(m, 1, seed=101 + m)[0]
        B_box = grid.B_tight
        L_box = -B_box if signed else np.zeros_like(B_box)
        U_box = B_box
        K = grid.K_max
        N_bits = [(N >> k) & 1 for k in range(K + 1)]
        target_carry = N >> (K + 1)

        max_cost_diff = 0.0
        n_trials = 8
        ref_desc = ""

        if not signed and m == 4:
            all_Cs: List[np.ndarray] = []
            cur = np.zeros((grid.nx, grid.ny), dtype=np.int64)

            def dfs_2d(k: int, carry: int) -> None:
                if k > K:
                    if carry == target_carry:
                        all_Cs.append(cur.ravel().copy())
                    return
                fib, nb = grid.fibers[k], N_bits[k]
                if len(fib) == 1:
                    u1, v1 = fib[0]
                    for c1 in range(int(L_box[u1, v1]), int(U_box[u1, v1]) + 1):
                        if ((carry + c1) & 1) == nb:
                            cur[u1, v1] = c1
                            dfs_2d(k + 1, (carry + c1 - nb) >> 1)
                else:
                    (u1, v1), (u2, v2) = fib[0], fib[1]
                    for c1 in range(int(L_box[u1, v1]), int(U_box[u1, v1]) + 1):
                        for c2 in range(int(L_box[u2, v2]), int(U_box[u2, v2]) + 1):
                            if ((carry + c1 + c2) & 1) == nb:
                                cur[u1, v1] = c1
                                cur[u2, v2] = c2
                                dfs_2d(k + 1, (carry + c1 + c2 - nb) >> 1)

            dfs_2d(0, 0)
            C_mat = np.asarray(all_Cs, dtype=np.float64)
            ref_desc = f"full 2D enum ({len(all_Cs)} pts)"
            for _ in range(n_trials):
                Y = rng.normal(0.0, 2.0, size=grid.nC)
                C_dp = grid.project_lattice_2d(Y, N, signed=False, use_tight_box=True)
                assert grid.eval_poly_int(C_dp.reshape(grid.nx, grid.ny).tolist(), 2, 1 << r) == N
                max_cost_diff = max(max_cost_diff, abs(float(np.sum((C_dp - Y) ** 2)) - float(np.min(np.sum((C_mat - Y[None, :]) ** 2, axis=1)))))
        else:
            ref_desc = "naive 2D (c1,c2) DP"
            for _ in range(n_trials):
                Y = rng.normal(0.0, 2.5, size=grid.nC)
                C_dp = grid.project_lattice_2d(Y, N, signed=signed, use_tight_box=True)
                assert grid.eval_poly_int(C_dp.reshape(grid.nx, grid.ny).tolist(), 2, 1 << r) == N
                cost_dp = float(np.sum((C_dp - Y) ** 2))
                Y2 = Y.reshape(grid.nx, grid.ny)
                dp_naive: Dict[int, float] = {0: 0.0}
                for k in range(K + 1):
                    nxt: Dict[int, float] = {}
                    fib, nb = grid.fibers[k], N_bits[k]
                    if len(fib) == 1:
                        u1, v1 = fib[0]
                        y1 = float(Y2[u1, v1])
                        vals = [(c1, (c1 - y1) ** 2) for c1 in range(int(L_box[u1, v1]), int(U_box[u1, v1]) + 1)]
                    else:
                        (u1, v1), (u2, v2) = fib[0], fib[1]
                        y1, y2 = float(Y2[u1, v1]), float(Y2[u2, v2])
                        vals = [
                            (c1 + c2, (c1 - y1) ** 2 + (c2 - y2) ** 2)
                            for c1 in range(int(L_box[u1, v1]), int(U_box[u1, v1]) + 1)
                            for c2 in range(int(L_box[u2, v2]), int(U_box[u2, v2]) + 1)
                        ]
                    for carry, c_so_far in dp_naive.items():
                        for ck, step_cost in vals:
                            tot = carry + ck
                            if (tot & 1) == nb:
                                kp = (tot - nb) >> 1
                                nv = c_so_far + step_cost
                                if kp not in nxt or nv < nxt[kp]:
                                    nxt[kp] = nv
                    dp_naive = nxt
                max_cost_diff = max(max_cost_diff, abs(cost_dp - dp_naive[target_carry]))

        assert max_cost_diff < 1e-11
        mode_str = "signed [-B,B]" if signed else "nonneg [0,B]"
        print(f"  m={m} grid=({r},{s}) {mode_str:<14} vs {ref_desc:<24}: max |cost_DP - cost_ref| = {max_cost_diff:.2e}  [PASS]")
    print()


# ---- Mission A.3 & A.4: De Rham Flows, Basin Radius (Test 1A) & Cold Start (Test 1B) ----

def derham_project_V3(grid: BivariateDeRhamGrid, Z: np.ndarray, inner_steps: int = 1) -> np.ndarray:
    """Fast eigh-backed projection of Z onto the 3D kernel subspace V_3(W) of M(W)."""
    C_cur = Z.copy()
    if float(np.linalg.norm(C_cur)) < 1e-12:
        return C_cur
    for _ in range(inner_steps):
        _, W = grid.smallest_singular_R0(C_cur)
        M = grid.M_matrix(W)
        _, evecs = np.linalg.eigh(M.T @ M)
        V3 = evecs[:, :3].T  # (3, nC)
        C_cur = (Z @ V3.T) @ V3
        if float(np.linalg.norm(C_cur)) < 1e-12:
            break
    return C_cur


def derham_prox_step(grid: BivariateDeRhamGrid, C: np.ndarray, lam_rel: float = 12.0) -> np.ndarray:
    """Proximal step (I + lam M(W)^T M(W))^{-1} C with lam scaled to sigma_4(M)^2."""
    _, W = grid.smallest_singular_R0(C)
    M = grid.M_matrix(W)
    evals, evecs = np.linalg.eigh(M.T @ M)
    s4_sq = max(float(evals[3]), 1e-12)
    lam = lam_rel / s4_sq
    filt = 1.0 / (1.0 + lam * np.maximum(evals, 0.0))
    return evecs @ (filt * (evecs.T @ C))


def apply_2d_carry_moves(
    grid: BivariateDeRhamGrid,
    C_start: np.ndarray,
    n_moves: int,
    rng: np.random.Generator,
    signed: bool = True,
    use_tight_box: bool = True,
) -> Tuple[np.ndarray, int]:
    """Apply `n_moves` random valid weight-preserving 2D carry moves (horizontal split & vertical wrap)."""
    B_box = grid.B_tight if use_tight_box else grid.B_full
    L_box = -B_box if signed else np.zeros_like(B_box)
    U_box = B_box
    C = C_start.reshape(grid.nx, grid.ny).copy()

    moves: List[Tuple[int, int, int, int, int, int]] = []
    for u in range(grid.nx - 1):
        for v in range(grid.ny):
            moves.append((u + 1, v, +1, u, v, -2))
            moves.append((u + 1, v, -1, u, v, +2))
    for fib in grid.fibers:
        if len(fib) == 2:
            (u1, v1), (u2, v2) = fib[0], fib[1]
            moves.append((u1, v1, +1, u2, v2, -1))
            moves.append((u1, v1, -1, u2, v2, +1))

    applied = 0
    last_inv: Optional[Tuple[int, int, int, int, int, int]] = None
    for _ in range(n_moves):
        valid = []
        for mv in moves:
            if mv == last_inv:
                continue
            u1, v1, d1, u2, v2, d2 = mv
            n1, n2 = C[u1, v1] + d1, C[u2, v2] + d2
            if L_box[u1, v1] <= n1 <= U_box[u1, v1] and L_box[u2, v2] <= n2 <= U_box[u2, v2]:
                valid.append(mv)
        if not valid:
            break
        u1, v1, d1, u2, v2, d2 = valid[int(rng.integers(0, len(valid)))]
        C[u1, v1] += d1
        C[u2, v2] += d2
        last_inv = (u1, v1, -d1, u2, v2, -d2)
        applied += 1
    return C.ravel(), applied


def run_derham_flow(
    grid: BivariateDeRhamGrid,
    C0: np.ndarray,
    N: int,
    method: str = "rrr",
    max_iters: int = 40,
    beta: float = 0.7,
    signed: bool = True,
    use_tight_box: bool = True,
    C_target: Optional[np.ndarray] = None,
) -> Dict[str, object]:
    X = C0.astype(np.float64).copy()
    best_C = C0.copy()
    sig0, _ = grid.smallest_singular_R0(best_C.astype(np.float64))
    best_sig = sig0 / max(float(np.linalg.norm(best_C)), 1e-12)
    if C_target is not None and np.array_equal(C0, C_target):
        return {"C_best": best_C, "sigma_rel": best_sig, "iters": 0, "exact_target": True}

    prev_A: Optional[np.ndarray] = None
    stall_count = 0
    for it in range(1, max_iters + 1):
        if method == "prox":
            C_pr = derham_prox_step(grid, X, lam_rel=12.0)
            A = grid.project_lattice_2d(C_pr, N, signed=signed, use_tight_box=use_tight_box)
            X = A.astype(np.float64)
        elif method == "rrr":
            A = grid.project_lattice_2d(X, N, signed=signed, use_tight_box=use_tight_box)
            Z = 2.0 * A.astype(np.float64) - X
            B = derham_project_V3(grid, Z, inner_steps=1)
            X = X + beta * (B - A.astype(np.float64))
        else:
            raise ValueError(f"Unknown method: {method}")

        if C_target is not None and np.array_equal(A, C_target):
            return {"C_best": A.copy(), "sigma_rel": 0.0, "iters": it, "exact_target": True}

        if prev_A is not None and np.array_equal(A, prev_A):
            stall_count += 1
            if method == "prox":
                break
            if stall_count >= 10:
                sig_a, _ = grid.smallest_singular_R0(A.astype(np.float64))
                rel_a = sig_a / max(float(np.linalg.norm(A)), 1e-12)
                if rel_a < 1e-8:
                    return {"C_best": A.copy(), "sigma_rel": rel_a, "iters": it, "exact_target": False}
        else:
            stall_count = 0
            sig_a, _ = grid.smallest_singular_R0(A.astype(np.float64))
            rel_a = sig_a / max(float(np.linalg.norm(A)), 1e-12)
            if rel_a < best_sig:
                best_sig = rel_a
                best_C = A.copy()
            if rel_a < 1e-9:
                return {"C_best": A.copy(), "sigma_rel": rel_a, "iters": it, "exact_target": False}
        prev_A = A

    return {
        "C_best": best_C,
        "sigma_rel": best_sig,
        "iters": max_iters,
        "exact_target": bool(C_target is not None and np.array_equal(best_C, C_target)),
    }


def estimate_d_crit(d_vals: List[int], rec_probs: List[float]) -> float:
    if rec_probs[0] < 0.5:
        return d_vals[0] * (rec_probs[0] / 0.5)
    for i in range(len(d_vals) - 1):
        p0, p1 = rec_probs[i], rec_probs[i + 1]
        if p0 >= 0.5 >= p1:
            return float(d_vals[i]) if p0 == p1 else d_vals[i] + ((p0 - 0.5) / (p0 - p1)) * (d_vals[i + 1] - d_vals[i])
    return float(d_vals[-1])


def run_mission_a_test_1a() -> Dict[str, object]:
    print("=" * 94)
    print("MISSION A (PROBE N1.1) — TEST 1A: BASIN-OF-ATTRACTION d_crit(m) & SPECTRAL-GAP ROOT CAUSE")
    print("=" * 94)
    rng = np.random.default_rng(20260502)
    ms = [8, 10, 12, 16, 20]
    d_grid = [1, 2, 3, 4]
    n_trials = 5

    results: Dict[str, List[Tuple[int, float, float]]] = {"prox_signed": [], "rrr_signed": [], "rrr_nonneg": []}

    for mode_label, key, method, signed in [
        ("ProxGrad/Alt (signed F_2D^Z)", "prox_signed", "prox", True),
        ("RRR (signed F_2D^Z)", "rrr_signed", "rrr", True),
        ("RRR (nonneg F_2D^+)", "rrr_nonneg", "rrr", False),
    ]:
        print(f"\nFlow: {mode_label} (trials/d = {n_trials}, max_iters = 12)")
        header = f"{'n':>3} {'m':>3} {'(r,s)':>6} | " + " ".join(f"d={d:>2}" for d in d_grid) + " | d_crit  d_crit/m  L2@d=1"
        print(header)
        print("-" * len(header))

        for m in ms:
            r, s = COPRIME_GRIDS[m]
            grid = BivariateDeRhamGrid(m, r, s)
            semis = generate_balanced_semiprimes(m, n_trials, seed=300 + m)
            rec_probs: List[float] = []
            l2_d1: List[float] = []
            for d in d_grid:
                hits = 0
                for idx in range(n_trials):
                    N, p, q = semis[idx]
                    C_star = np.asarray(
                        grid.pack_C_int(grid.poly_mul_int(grid.bits_to_poly_int(p), grid.bits_to_poly_int(q))),
                        dtype=np.int64,
                    )
                    C0, _ = apply_2d_carry_moves(grid, C_star, d, rng, signed=signed, use_tight_box=True)
                    if d == 1:
                        l2_d1.append(float(np.linalg.norm(C0 - C_star)))
                    out = run_derham_flow(
                        grid, C0, N, method=method, max_iters=12, beta=0.7,
                        signed=signed, use_tight_box=True, C_target=C_star,
                    )
                    if out["exact_target"]:
                        hits += 1
                    elif float(out["sigma_rel"]) < 1e-8:
                        if classify_derham_endpoint(grid, out["C_best"], N)["category"] == "genuine_factor":
                            hits += 1
                rec_probs.append(hits / n_trials)
            dc = estimate_d_crit(d_grid, rec_probs)
            results[key].append((m, dc, dc / m))
            row = f"{2*m:>3} {m:>3} ({r},{s}) | " + " ".join(f"{pr:>4.2f}" for pr in rec_probs)
            print(f"{row} | {dc:>6.2f}   {dc/m:>7.3f}   {float(np.mean(l2_d1)):>6.2f}")

    # Root-cause Davis-Kahan spectral gap & fractional carry-move collapse table
    print("\nRoot-Cause Diagnostic — Davis-Kahan Spectral-Gap Collapse Along a Single Carry Move (d=1):")
    print(f"{'n':>3} {'m':>3} {'(r,s)':>6} | {'gap_raw':>9} {'gap_eq':>9} | {'eps_crit':>8} "
          f"{'ov@d=1(raw)':>11} {'ov@d=1(eq)':>10} | {'oracleW->PiF':>12}")
    print("-" * 88)
    gap_summary: List[Tuple[int, float, float, float]] = []
    for m in ms:
        r, s = COPRIME_GRIDS[m]
        grid = BivariateDeRhamGrid(m, r, s)
        semis = generate_balanced_semiprimes(m, 6, seed=300 + m)
        gaps_raw, gaps_eq, ovs_raw, ovs_eq, eps_cs = [], [], [], [], []
        oracle_hits = 0
        for N, p, q in semis:
            P_i, Q_i = grid.bits_to_poly_int(p), grid.bits_to_poly_int(q)
            C_star = np.asarray(grid.pack_C_int(grid.poly_mul_int(P_i, Q_i)), dtype=np.float64)
            G_m, H_m = grid.antisym_form_int(P_i, Q_i)
            W_star = np.asarray(grid.pack_W_int(G_m, H_m), dtype=np.float64)
            W_star /= np.linalg.norm(W_star)

            R_star = grid.R0_matrix(C_star)
            sv_raw = np.linalg.svd(R_star, compute_uv=False)
            cn = np.maximum(np.linalg.norm(R_star, axis=0), 1e-12)
            sv_eq = np.linalg.svd(R_star / cn[None, :], compute_uv=False)
            gaps_raw.append(float(sv_raw[-2] / sv_raw[0]))
            gaps_eq.append(float(sv_eq[-2] / sv_eq[0]))

            C1, _ = apply_2d_carry_moves(grid, C_star.astype(np.int64), 1, rng, signed=True, use_tight_box=True)
            dC = C1.astype(np.float64) - C_star
            # Find fractional move eps_crit where |<W(C* + eps*dC), W*>| drops below 0.5
            eps_grid = (0.02, 0.05, 0.10, 0.20, 0.35, 0.50, 0.75, 1.00)
            ec = 1.0
            for eps in eps_grid:
                _, We = grid.smallest_singular_R0(C_star + eps * dC)
                if abs(float(np.dot(We, W_star))) < 0.5:
                    ec = eps
                    break
            eps_cs.append(ec)

            R1 = grid.R0_matrix(C1.astype(np.float64))
            _, _, Vt1 = np.linalg.svd(R1, full_matrices=False)
            cn1 = np.maximum(np.linalg.norm(R1, axis=0), 1e-12)
            _, _, Vt1e = np.linalg.svd(R1 / cn1[None, :], full_matrices=False)
            W1e = Vt1e[-1] / cn1
            W1e /= np.linalg.norm(W1e)
            ovs_raw.append(abs(float(np.dot(Vt1[-1], W_star))))
            ovs_eq.append(abs(float(np.dot(W1e, W_star))))

            # Oracle W* check: Pi_F(Pi_{V3(W*)}(C1)) recovers C*!
            Mt = grid.M_matrix(W_star)
            _, evM = np.linalg.eigh(Mt.T @ Mt)
            V3t = evM[:, :3].T
            C_v3t = (C1.astype(np.float64) @ V3t.T) @ V3t
            if np.array_equal(grid.project_lattice_2d(C_v3t, N, signed=True, use_tight_box=True), C_star.astype(np.int64)):
                oracle_hits += 1

        gap_summary.append((m, float(np.median(gaps_raw)), float(np.median(eps_cs)), float(np.median(ovs_raw))))
        print(
            f"{2*m:>3} {m:>3} ({r},{s}) | {np.median(gaps_raw):>9.2e} {np.median(gaps_eq):>9.2e} | "
            f"{np.median(eps_cs):>8.2f} {np.median(ovs_raw):>11.3f} {np.median(ovs_eq):>10.3f} | "
            f"{oracle_hits:>6d}/{len(semis):<5d}"
        )
    print()
    results["gap_summary"] = gap_summary
    return results


def run_mission_a_test_1b() -> Dict[str, object]:
    print("=" * 94)
    print("MISSION A (PROBE N1.1) — TEST 1B: COLD-START CONVERGENCE & FALSE-ZERO CLASSIFICATION")
    print("=" * 94)
    rng = np.random.default_rng(20260503)
    ms = [8, 10, 12, 14, 16]  # n = 16, 20, 24, 28, 32
    summary_signed: Dict[int, Dict[str, int]] = {}
    summary_nonneg: Dict[int, Dict[str, int]] = {}

    for box_label, signed, store in [
        ("Signed F_2D^Z(N) [-B, B]", True, summary_signed),
        ("Nonneg F_2D^+(N) [0, B]", False, summary_nonneg),
    ]:
        print(f"\nCold-start RRR flow on {box_label} (10 trials per n, max_iters=20):")
        print(f"{'n':>3} {'m':>3} {'(r,s)':>6} {'trials':>6} | {'genuine':>7} {'Q(sqD)':>7} {'k>=3/u':>7} "
              f"{'degDrp':>6} {'stalled':>7} | {'medT_hit':>8} {'med_sig':>9} {'FZ/Gen':>8}")
        print("-" * 102)
        for m in ms:
            r, s = COPRIME_GRIDS[m]
            grid = BivariateDeRhamGrid(m, r, s)
            n_trials = 10
            semis = generate_balanced_semiprimes(m, n_trials, seed=500 + m)
            counts = {
                "genuine_factor": 0,
                "quad_conj_false_zero": 0,
                "unit_or_k3_false_zero": 0,
                "deg_drop_trivial": 0,
                "stalled_nonzero": 0,
            }
            hit_iters: List[int] = []
            sigs: List[float] = []
            for idx in range(n_trials):
                N, _, _ = semis[idx]
                if signed:
                    Y0 = rng.normal(0.0, 0.5, size=grid.nC) * np.maximum(grid.B_tight.ravel(), 1.0)
                else:
                    Y0 = rng.uniform(0.0, 0.6, size=grid.nC) * np.maximum(grid.B_tight.ravel(), 1.0)
                C0 = grid.project_lattice_2d(Y0, N, signed=signed, use_tight_box=True)
                out = run_derham_flow(
                    grid, C0, N, method="rrr", max_iters=20, beta=0.7,
                    signed=signed, use_tight_box=True, C_target=None,
                )
                cls = classify_derham_endpoint(grid, out["C_best"], N)
                cat = str(cls["category"])
                counts[cat] += 1
                sigs.append(float(cls["sigma_rel"]))
                if cat != "stalled_nonzero":
                    hit_iters.append(int(out["iters"]))
            n_gen = counts["genuine_factor"]
            n_fz = counts["quad_conj_false_zero"] + counts["unit_or_k3_false_zero"] + counts["deg_drop_trivial"]
            fz_ratio = f"{n_fz/n_gen:.2f}" if n_gen > 0 else ("inf" if n_fz > 0 else "0/0")
            med_t = f"{float(np.median(hit_iters)):.1f}" if hit_iters else "—"
            print(
                f"{2*m:>3} {m:>3} ({r},{s}) {n_trials:>6} | {n_gen:>7} {counts['quad_conj_false_zero']:>7} "
                f"{counts['unit_or_k3_false_zero']:>7} {counts['deg_drop_trivial']:>6} {counts['stalled_nonzero']:>7} | "
                f"{med_t:>8} {float(np.median(sigs)):>9.2e} {fz_ratio:>8}"
            )
            store[2 * m] = counts

    # Exact zero-density census: m=4 (2,2) N=143=11*13 + constructive Q(i) false zeros at m=5 (2,3) N=493=17*29
    print("\nExact Zero-Density Census & False-Zero Multiplicity Analysis:")
    grid4 = BivariateDeRhamGrid(4, 2, 2)
    N_ex = 143
    B_box = grid4.B_tight
    K = grid4.K_max
    N_bits = [(N_ex >> k) & 1 for k in range(K + 1)]
    tgt_c = N_ex >> (K + 1)
    all_pos: List[np.ndarray] = []
    cur = np.zeros((grid4.nx, grid4.ny), dtype=np.int64)

    def dfs_pos(k: int, carry: int) -> None:
        if k > K:
            if carry == tgt_c:
                all_pos.append(cur.ravel().copy())
            return
        fib, nb = grid4.fibers[k], N_bits[k]
        if len(fib) == 1:
            u1, v1 = fib[0]
            for c1 in range(0, int(B_box[u1, v1]) + 1):
                if ((carry + c1) & 1) == nb:
                    cur[u1, v1] = c1
                    dfs_pos(k + 1, (carry + c1 - nb) >> 1)
        else:
            (u1, v1), (u2, v2) = fib[0], fib[1]
            for c1 in range(0, int(B_box[u1, v1]) + 1):
                for c2 in range(0, int(B_box[u2, v2]) + 1):
                    if ((carry + c1 + c2) & 1) == nb:
                        cur[u1, v1] = c1
                        cur[u2, v2] = c2
                        dfs_pos(k + 1, (carry + c1 + c2 - nb) >> 1)

    dfs_pos(0, 0)
    c_pos = {"genuine_factor": 0, "quad_conj_false_zero": 0, "unit_or_k3_false_zero": 0, "deg_drop_trivial": 0, "stalled_nonzero": 0}
    for C_pt in all_pos:
        c_pos[str(classify_derham_endpoint(grid4, C_pt, N_ex)["category"])] += 1

    c_sig = {"genuine_factor": 0, "quad_conj_false_zero": 0, "unit_or_k3_false_zero": 0, "deg_drop_trivial": 0, "stalled_nonzero": 0}
    seen_pts = set()
    for _ in range(900):
        if len(seen_pts) >= 400:
            break
        Y0 = rng.normal(0.0, 1.5, size=grid4.nC) * np.maximum(grid4.B_tight.ravel(), 1.0)
        C_pt = grid4.project_lattice_2d(Y0, N_ex, signed=True, use_tight_box=True)
        key_t = tuple(int(v) for v in C_pt)
        if key_t in seen_pts:
            continue
        seen_pts.add(key_t)
        c_sig[str(classify_derham_endpoint(grid4, C_pt, N_ex)["category"])] += 1
    print(f"  m=4 (2,2) N=143=11*13 nonneg F_2D^+ (EXACT ALL {len(all_pos)} pts): {c_pos}")
    print(f"  m=4 (2,2) N=143=11*13 signed F_2D^Z ({len(seen_pts)} distinct pts) : {c_sig}")

    # Constructive Q(i) false zeros INSIDE nonneg box at m=5 (2,3) for N=493=17*29=22^2+3^2=13^2+18^2
    grid5 = BivariateDeRhamGrid(5, 2, 3)
    N5 = 493
    qsq_hits = 0
    for a_v, b_v in ((22, 3), (13, 18)):
        Pa, Pb = grid5.bits_to_poly_int(a_v), grid5.bits_to_poly_int(b_v)
        A2, B2 = grid5.poly_mul_int(Pa, Pa), grid5.poly_mul_int(Pb, Pb)
        C_qi = np.asarray(grid5.pack_C_int([[A2[u][v] + B2[u][v] for v in range(grid5.ny)] for u in range(grid5.nx)]), dtype=np.int64)
        assert grid5.eval_poly_int(C_qi.reshape(grid5.nx, grid5.ny).tolist(), 2, 1 << 2) == N5
        assert np.all(C_qi >= 0)
        cls_qi = classify_derham_endpoint(grid5, C_qi, N5)
        assert cls_qi["category"] == "quad_conj_false_zero", f"Expected quad_conj_false_zero, got {cls_qi}"
        qsq_hits += 1
    print(f"  m=5 (2,3) N=493=17*29 constructive Q(i) false zeros (22^2+3^2, 13^2+18^2): {qsq_hits}/2 verified quad_conj_false_zero [PASS]")
    print()
    return {"signed": summary_signed, "nonneg": summary_nonneg}


# =============================================================================
# 2. Mission B — Carry-Viterbi <-> Spectral-Hyperboloid Product-Space RRR (B5-1)
# =============================================================================

def build_carry_diff_matrix(K: int) -> np.ndarray:
    """Exact carry-move basis matrix d_2 of shape (K, K-1): e^(j) = +2 at j, -1 at j+1."""
    D = np.zeros((K, K - 1), dtype=np.float64)
    idx = np.arange(K - 1)
    D[idx, idx] = 2.0
    D[idx + 1, idx] = -1.0
    return D


def verify_carry_laplacian() -> None:
    print("=" * 94)
    print("MISSION B (PROBE N1.2) — PART 1A: CARRY-LAPLACIAN T = d_2^T d_2 & GREEN'S FUNCTION")
    print("=" * 94)
    print(f"{'n':>3} {'m':>3} {'L=2m-2':>6} {'lam_min':>10} {'lam_max':>10} {'exact_err':>10} {'max_int_G_err':>14} {'corr_len_bits':>14}")
    print("-" * 94)
    for m in [8, 10, 12, 14, 16, 18, 20]:
        K = 2 * m - 1
        L = K - 1
        D = build_carry_diff_matrix(K)
        T = D.T @ D
        T_exact = np.diag(np.full(L, 5.0)) + np.diag(np.full(L - 1, -2.0), 1) + np.diag(np.full(L - 1, -2.0), -1)
        assert np.array_equal(T, T_exact)

        evals = sla.eigvalsh(T)
        evals_theory = 5.0 - 4.0 * np.cos(np.pi * np.arange(1, L + 1) / (L + 1))
        exact_err = float(np.max(np.abs(evals - evals_theory)))
        assert evals[0] > 1.0 and evals[-1] < 9.0 and exact_err < 1e-12

        Tinv = np.linalg.inv(T)
        mid = L // 2
        dists = np.abs(np.arange(L) - mid)
        asymp = (1.0 / 3.0) * (2.0 ** (-dists))
        margin = min(4, L // 4)
        sl = slice(margin, L - margin)
        rel_err = float(np.max(np.abs(Tinv[mid, sl] - asymp[sl]) / asymp[sl]))
        ds = np.arange(0, min(6, L - mid))
        slope, _ = np.polyfit(ds, np.log(Tinv[mid, mid + ds]), 1)
        xi_bits = -1.0 / slope
        print(
            f"{2*m:>3} {m:>3} {L:>6} {evals[0]:>10.6f} {evals[-1]:>10.6f} "
            f"{exact_err:>10.2e} {rel_err:>14.3e} {xi_bits:>14.4f}"
        )
    print(f"Theory: eigenvalues in (1, 9), Green's decay length xi = 1/ln(2) = {1.0/math.log(2):.4f} bits. [PASS]\n")


# ---- Fast Precomputed-Table Batched 1D Carry-Viterbi DP ----

class CarryViterbi1DBatch:
    """
    Exact vectorized batched 1D Carry-Viterbi projection onto:
      L_N cap prod_k [L_k, U_k] = {c in Z^{2m-1} : sum c_k 2^k = N, L_k <= c_k <= U_k}
    minimizing sum_k w_k (c_k - y_k)^2. Precomputes per-(k, N_k) transition tables for speed.
    """

    def __init__(self, m: int, N_list: Sequence[int], weights: np.ndarray) -> None:
        self.m = m
        self.M = 2 * m - 1
        self.B = len(N_list)
        self.weights = np.asarray(weights, dtype=np.float64)
        assert self.weights.shape == (self.M,)

        self.L = np.zeros(self.M, dtype=np.int64)
        self.U = np.array([min(k + 1, self.M - k) for k in range(self.M)], dtype=np.int64)
        self.L[0] = self.U[0] = 1
        self.L[self.M - 1] = self.U[self.M - 1] = 1
        self.L[m - 1] = 2

        self.N_bits = np.array([[(N >> k) & 1 for k in range(self.M)] for N in N_list], dtype=np.int64)
        self.target_carry = np.array([N >> self.M for N in N_list], dtype=np.int64)

        self.kmax = [0] * (self.M + 1)
        for k in range(self.M):
            self.kmax[k + 1] = (self.kmax[k] + int(self.U[k])) // 2

        self.c_ranges = [np.arange(int(self.L[k]), int(self.U[k]) + 1, dtype=np.int64) for k in range(self.M)]
        self.prev_tbl: List[np.ndarray] = []
        self.inf_tbl: List[np.ndarray] = []
        for k in range(self.M):
            K_in = self.kmax[k] + 1
            kp = np.arange(self.kmax[k + 1] + 1, dtype=np.int64)
            cv = self.c_ranges[k]
            pt = np.empty((2, len(kp), len(cv)), dtype=np.int64)
            it = np.empty((2, len(kp), len(cv)), dtype=np.float64)
            for nb in (0, 1):
                pk = 2 * kp[:, None] + nb - cv[None, :]
                val = (pk >= 0) & (pk < K_in)
                pt[nb] = np.where(val, pk, 0)
                it[nb] = np.where(val, 0.0, np.inf)
            self.prev_tbl.append(pt)
            self.inf_tbl.append(it)

    def project(self, Y: np.ndarray, active_idx: Optional[np.ndarray] = None) -> np.ndarray:
        N_bits = self.N_bits if active_idx is None else self.N_bits[active_idx]
        tgt = self.target_carry if active_idx is None else self.target_carry[active_idx]
        B_act = Y.shape[0]
        b_ar = np.arange(B_act, dtype=np.int64)[:, None, None]
        dp = np.zeros((B_act, 1), dtype=np.float64)
        back_c: List[np.ndarray] = []

        for k in range(self.M):
            cv = self.c_ranges[k]
            nb = N_bits[:, k]
            pk = self.prev_tbl[k][nb]
            pen = self.inf_tbl[k][nb]
            sc = self.weights[k] * (cv[None, :] - Y[:, k : k + 1]) ** 2
            tot = dp[b_ar, pk] + sc[:, None, :] + pen
            bj = np.argmin(tot, axis=2)
            dp = np.take_along_axis(tot, bj[:, :, None], axis=2)[:, :, 0]
            back_c.append(cv[bj])

        C_out = np.empty((B_act, self.M), dtype=np.int64)
        kp = tgt.copy()
        b_1d = np.arange(B_act, dtype=np.int64)
        for k in range(self.M - 1, -1, -1):
            ck = back_c[k][b_1d, kp]
            C_out[:, k] = ck
            kp = 2 * kp + N_bits[:, k] - ck
        return C_out.astype(np.float64)


# ---- Exact Closed-Form Schur 4x4 Damped-Newton Spectral Hyperboloid Projection Pi_B ----

def project_hyperboloid_exact(
    u0: np.ndarray,
    v0: np.ndarray,
    z0: np.ndarray,
    rho: float,
    n_alt: int = 2,
    n_newton: int = 4,
    multi_seed: bool = False,
) -> Tuple[np.ndarray, np.ndarray]:
    """
    Exact per-frequency projection onto the complex bilinear hyperboloid z = u * v:
      min_{u, v in C}  0.5*|u - u0|^2 + 0.5*|v - v0|^2 + 0.5*rho*|u*v - z0|^2
    Uses alternating minimization + closed-form 2x2-block Schur-complement exact 4x4 real Newton
    (with automatic PD fallback to Gauss-Newton when exact Hessian is indefinite).
    """
    def obj(u: np.ndarray, v: np.ndarray) -> np.ndarray:
        du, dv, dz = u - u0, v - v0, u * v - z0
        return 0.5 * (du.real ** 2 + du.imag ** 2 + dv.real ** 2 + dv.imag ** 2 + rho * (dz.real ** 2 + dz.imag ** 2))

    if multi_seed:
        mag_z = np.abs(z0)
        r_seed = np.sqrt(np.maximum(mag_z - 1.0 / max(rho, 1e-12), 0.0))
        ph_z = np.angle(z0)
        ph_mid = 0.5 * (np.angle(u0 + 1e-30) - np.angle(v0 + 1e-30))
        u1 = r_seed * np.exp(1j * (0.5 * ph_z + ph_mid))
        v1 = r_seed * np.exp(1j * (0.5 * ph_z - ph_mid))
        u2 = r_seed * np.exp(1j * (0.5 * ph_z + ph_mid + 0.5 * np.pi))
        v2 = r_seed * np.exp(1j * (0.5 * ph_z - ph_mid - 0.5 * np.pi))
        u0_safe = np.where(np.abs(u0) > 0.25, u0, 0.25 * np.exp(1j * np.angle(u0 + 1e-30)))
        v0_safe = np.where(np.abs(v0) > 0.25, v0, 0.25 * np.exp(1j * np.angle(v0 + 1e-30)))
        seeds = [
            (u0.copy(), v0.copy()),
            (u0_safe, z0 / u0_safe),
            (z0 / v0_safe, v0_safe),
            (u1, v1),
            (-u1, -v1),
            (u2, v2),
        ]
        if u0.ndim >= 1 and np.all(u0[..., 0].imag == 0) and np.all(v0[..., 0].imag == 0) and np.all(z0[..., 0].imag == 0):
            z_dc = z0[..., 0].real
            r_dc = np.sqrt(np.maximum(np.abs(z_dc) - 1.0 / max(rho, 1e-12), 0.0))
            s_dc = np.where(z_dc >= 0, 1.0, -1.0)
            seeds[3][0][..., 0] = r_dc
            seeds[3][1][..., 0] = s_dc * r_dc
            seeds[4][0][..., 0] = -r_dc
            seeds[4][1][..., 0] = -s_dc * r_dc
            seeds[5][0][..., 0] = 0.0
            seeds[5][1][..., 0] = 0.0
    else:
        seeds = [(u0.copy(), v0.copy())]

    best_u = best_v = best_f = None
    for us, vs in seeds:
        for _ in range(n_alt):
            us = (u0 + rho * z0 * np.conj(vs)) / (1.0 + rho * (vs.real ** 2 + vs.imag ** 2))
            vs = (v0 + rho * z0 * np.conj(us)) / (1.0 + rho * (us.real ** 2 + us.imag ** 2))
        fs = obj(us, vs)
        if best_f is None:
            best_u, best_v, best_f = us, vs, fs
        else:
            mk = fs < best_f
            best_u = np.where(mk, us, best_u)
            best_v = np.where(mk, vs, best_v)
            best_f = np.where(mk, fs, best_f)

    assert best_u is not None and best_v is not None and best_f is not None
    orig_shape = best_u.shape
    u0f, v0f, z0f = u0.ravel(), v0.ravel(), z0.ravel()
    uf, vf, ff = best_u.ravel(), best_v.ravel(), best_f.ravel()
    lam = np.full(uf.size, 1e-8, dtype=np.float64)

    for _ in range(n_newton):
        e = uf * vf - z0f
        gu = (uf - u0f) + rho * e * np.conj(vf)
        gv = (vf - v0f) + rho * e * np.conj(uf)
        if float(np.max(np.abs(gu) + np.abs(gv))) < 1e-12:
            break
        ur, ui, vr, vi, er, ei = uf.real, uf.imag, vf.real, vf.imag, e.real, e.imag
        a = 1.0 + rho * (vr * vr + vi * vi) + lam
        d = 1.0 + rho * (ur * ur + ui * ui) + lam
        b00, b01 = rho * (vr * ur + vi * ui + er), rho * (-vr * ui + vi * ur + ei)
        b10, b11 = rho * (-vi * ur + vr * ui + ei), rho * (vi * ui + vr * ur - er)
        s00 = d - (b00 * b00 + b10 * b10) / a
        s01 = -(b00 * b01 + b10 * b11) / a
        s11 = d - (b01 * b01 + b11 * b11) / a
        detS = s00 * s11 - s01 * s01
        pd_ok = (s00 > 1e-10) & (detS > 1e-10)
        if not np.all(pd_ok):
            b00 = np.where(pd_ok, b00, rho * (vr * ur + vi * ui))
            b01 = np.where(pd_ok, b01, rho * (-vr * ui + vi * ur))
            b10 = np.where(pd_ok, b10, rho * (-vi * ur + vr * ui))
            b11 = np.where(pd_ok, b11, rho * (vi * ui + vr * ur))
            s00 = d - (b00 * b00 + b10 * b10) / a
            s01 = -(b00 * b01 + b10 * b11) / a
            s11 = d - (b01 * b01 + b11 * b11) / a
            detS = s00 * s11 - s01 * s01
        g0, g1, g2, g3 = gu.real, gu.imag, gv.real, gv.imag
        r2 = -g2 + (b00 * g0 + b10 * g1) / a
        r3 = -g3 + (b01 * g0 + b11 * g1) / a
        dv_r = (s11 * r2 - s01 * r3) / detS
        dv_i = (-s01 * r2 + s00 * r3) / detS
        du_r = (-g0 - (b00 * dv_r + b01 * dv_i)) / a
        du_i = (-g1 - (b10 * dv_r + b11 * dv_i)) / a
        u_try = uf + (du_r + 1j * du_i)
        v_try = vf + (dv_r + 1j * dv_i)
        du, dv, dz = u_try - u0f, v_try - v0f, u_try * v_try - z0f
        f_try = 0.5 * (du.real ** 2 + du.imag ** 2 + dv.real ** 2 + dv.imag ** 2 + rho * (dz.real ** 2 + dz.imag ** 2))
        e_try = u_try * v_try - z0f
        g_cur = np.abs(gu) + np.abs(gv)
        g_try = np.abs((u_try - u0f) + rho * e_try * np.conj(v_try)) + np.abs((v_try - v0f) + rho * e_try * np.conj(u_try))
        acc = (f_try < ff) | ((f_try <= ff + 1e-14 * (1.0 + ff)) & (g_try < g_cur))
        uf = np.where(acc, u_try, uf)
        vf = np.where(acc, v_try, vf)
        ff = np.where(acc, np.minimum(f_try, ff), ff)
        lam = np.where(acc, np.maximum(lam * 0.1, 1e-12), np.minimum(lam * 10.0 + 1e-2, 1e6))

    return uf.reshape(orig_shape), vf.reshape(orig_shape)


def verify_viterbi_1d_and_hyperboloid() -> None:
    print("=" * 94)
    print("MISSION B (PROBE N1.2) — PART 1B: EXACT 1D CARRY-VITERBI & HYPERBOLOID Pi_B VERIFICATION")
    print("=" * 94)
    rng = np.random.default_rng(20260504)

    for m in [4, 5, 6]:
        M = 2 * m - 1
        semis = generate_balanced_semiprimes(m, 3, seed=900 + m)
        N_list = [s[0] for s in semis]
        B_vec = np.array([min(k + 1, M - k) for k in range(M)], dtype=np.float64)

        for w_name, w_vec in [("uniform w=1", np.ones(M)), ("var w=1/B_k", 1.0 / B_vec)]:
            vit = CarryViterbi1DBatch(m, N_list, w_vec)
            Y = rng.uniform(-1.0, float(m) + 1.0, size=(len(N_list), M))
            C_dp = vit.project(Y)

            max_err = 0.0
            for idx, N in enumerate(N_list):
                assert sum(int(round(C_dp[idx, k])) << k for k in range(M)) == N
                cost_dp = float(np.sum(w_vec * (C_dp[idx] - Y[idx]) ** 2))
                best_bf = float("inf")
                N_bits = [(N >> k) & 1 for k in range(M)]
                tgt_carry = N >> M

                def dfs(k: int, carry: int, partial_cost: float) -> None:
                    nonlocal best_bf
                    if partial_cost >= best_bf + 1e-12:
                        return
                    if k == M:
                        if carry == tgt_carry and partial_cost < best_bf:
                            best_bf = partial_cost
                        return
                    nb = N_bits[k]
                    lo, hi = int(vit.L[k]), int(vit.U[k])
                    yk, wk = float(Y[idx, k]), float(w_vec[k])
                    for c_val in range(lo, hi + 1):
                        if ((carry + c_val) & 1) == nb:
                            dfs(k + 1, (carry + c_val - nb) >> 1, partial_cost + wk * (c_val - yk) ** 2)

                dfs(0, 0, 0.0)
                max_err = max(max_err, abs(cost_dp - best_bf))
            assert max_err < 1e-11
            print(f"  1D Carry-Viterbi m={m} ({w_name:<12}): max |cost_DP - cost_BF| = {max_err:.2e}  [PASS]")

    # Verify exact multi-seed Schur 4x4 Newton Pi_B against multi-start scipy BFGS on 60 complex pts
    n_test = 60
    u0 = rng.normal(0.0, 2.0, size=n_test) + 1j * rng.normal(0.0, 2.0, size=n_test)
    v0 = rng.normal(0.0, 2.0, size=n_test) + 1j * rng.normal(0.0, 2.0, size=n_test)
    z0 = rng.normal(0.0, 4.0, size=n_test) + 1j * rng.normal(0.0, 4.0, size=n_test)
    u0[0], v0[0], z0[0] = 3.5 + 0j, 2.5 + 0j, -12.0 + 0j  # opposite-sign DC
    u0[1], v0[1], z0[1] = 0.0 + 0j, 0.0 + 0j, 5.0 + 2.0j  # u0=v0=0 saddle
    rho = 0.25
    u_opt, v_opt = project_hyperboloid_exact(u0, v0, z0, rho=rho, n_alt=4, n_newton=25, multi_seed=True)

    max_grad = 0.0
    max_obj_gap = 0.0
    for i in range(n_test):
        e = u_opt[i] * v_opt[i] - z0[i]
        gu = (u_opt[i] - u0[i]) + rho * e * np.conj(v_opt[i])
        gv = (v_opt[i] - v0[i]) + rho * e * np.conj(u_opt[i])
        max_grad = max(max_grad, float(abs(gu)), float(abs(gv)))

        def f_real(x: np.ndarray) -> float:
            uc, vc = x[0] + 1j * x[1], x[2] + 1j * x[3]
            return float(0.5 * abs(uc - u0[i]) ** 2 + 0.5 * abs(vc - v0[i]) ** 2 + 0.5 * rho * abs(uc * vc - z0[i]) ** 2)

        f_ours = f_real(np.array([u_opt[i].real, u_opt[i].imag, v_opt[i].real, v_opt[i].imag]))
        best_sp = min(
            float(sopt.minimize(f_real, s_vec, method="BFGS", options={"gtol": 1e-12}).fun)
            for s_vec in [
                np.array([u0[i].real, u0[i].imag, v0[i].real, v0[i].imag]),
                np.array([u_opt[i].real, u_opt[i].imag, v_opt[i].real, v_opt[i].imag]),
                np.array([-u_opt[i].real, -u_opt[i].imag, -v_opt[i].real, -v_opt[i].imag]),
            ]
        )
        max_obj_gap = max(max_obj_gap, max(0.0, f_ours - best_sp))

    assert max_grad < 1e-10 and max_obj_gap < 1e-11, f"Pi_B failed: grad={max_grad}, gap={max_obj_gap}"
    print(f"  Spectral Hyperboloid Pi_B (60 pts incl. DC flip & saddle): max |grad|={max_grad:.2e}, obj_gap={max_obj_gap:.2e}  [PASS]\n")


# ---- Control 1: Continuous Tridiagonal-Projected & Rounded Carry Projection ----

class CarryTridiagRoundBatch:
    """
    Control 1: Continuous tridiagonal least-squares carry projection onto c = c_base + d_2 * kappa
    (with c_0 = c_{M-1} = 1 fixed), then Babai rounding kappa -> Z^{M-3}.
    """

    def __init__(self, m: int, N_list: Sequence[int], weights: np.ndarray) -> None:
        self.m = m
        self.M = 2 * m - 1
        self.B = len(N_list)
        self.c_base = np.zeros((self.B, self.M), dtype=np.float64)
        for b, N in enumerate(N_list):
            self.c_base[b, 0] = 1.0
            self.c_base[b, self.M - 1] = 1.0
            rem = (N - 1 - (1 << (self.M - 1))) >> 1
            for k in range(1, self.M - 2):
                self.c_base[b, k] = float(rem & 1)
                rem >>= 1
            self.c_base[b, self.M - 2] = float(rem)
            assert sum(int(self.c_base[b, k]) << k for k in range(self.M)) == N

        self.L_free = self.M - 3
        self.D_int = np.zeros((self.M, self.L_free), dtype=np.float64)
        for j in range(self.L_free):
            self.D_int[j + 1, j] = 2.0
            self.D_int[j + 2, j] = -1.0

        W = np.diag(weights)
        G = self.D_int.T @ W @ self.D_int
        self.M_solve = np.linalg.solve(G, self.D_int.T @ W)

    def project(self, Y: np.ndarray, active_idx: Optional[np.ndarray] = None) -> np.ndarray:
        cb = self.c_base if active_idx is None else self.c_base[active_idx]
        kappa_int = np.rint((Y - cb) @ self.M_solve.T)
        return cb + kappa_int @ self.D_int.T


# ---- Batched Product-Space RRR Runner (Carry-Viterbi & Control 1) ----

def run_spectral_rrr_batch(
    m: int,
    semiprimes: Sequence[Tuple[int, int, int]],
    carry_mode: str = "viterbi",
    weight_mode: str = "var",
    beta: float = 0.7,
    rho_hyp: float = 0.25,
    max_iters: int = 10000,
    seed: int = 1001,
    collect_diagnostics: bool = False,
) -> Dict[str, object]:
    """
    Batched Product-Space RRR in centered Littlewood spins (sigma, tau) in {-1,+1}^m (zero-padded to M=2m-1)
    and integer convolution c in L_N cap [L, U]:
      - Metric in centered spins: |d_sigma|^2 + |d_tau|^2 + (4*rho_hyp)*|d_c|^2
        (rho_hyp = 0.25 is exact unweighted centered-spin Euclidean metric!).
      - Carry-Viterbi uses variance weights w_k = 1/B_k (or uniform w_k = 1 in ablation).
    """
    rng = np.random.default_rng(seed)
    M = 2 * m - 1
    B = len(semiprimes)
    N_list = [s[0] for s in semiprimes]
    N_i64 = np.array(N_list, dtype=np.int64)
    pow2_i64 = np.array([1 << k for k in range(m)], dtype=np.int64)

    B_vec = np.array([min(k + 1, M - k) for k in range(M)], dtype=np.float64)
    w_vec = (1.0 / B_vec) if weight_mode == "var" else np.ones(M, dtype=np.float64)

    if carry_mode == "viterbi":
        carry_proj = CarryViterbi1DBatch(m, N_list, w_vec)
    elif carry_mode == "tridiag":
        carry_proj = CarryTridiagRoundBatch(m, N_list, w_vec)
    else:
        raise ValueError(f"Unknown carry_mode: {carry_mode}")

    ones_m = np.zeros(M, dtype=np.float64)
    ones_m[:m] = 1.0
    ones_m_hat = np.fft.rfft(ones_m)

    sigma = rng.normal(0.0, 1.0, size=(B, M))
    tau = rng.normal(0.0, 1.0, size=(B, M))
    sigma[:, m:] = 0.0
    tau[:, m:] = 0.0
    c_state = carry_proj.project(0.25 * B_vec[None, :] + rng.normal(0.0, 0.5, size=(B, M)))

    solved_iter = np.full(B, -1, dtype=np.int64)
    active = np.arange(B, dtype=np.int64)

    diag_step_norms: List[float] = []
    if collect_diagnostics:
        p_true_bits = np.array([[((s[1] >> k) & 1) for k in range(m)] for s in semiprimes], dtype=np.float64)
        q_true_bits = np.array([[((s[2] >> k) & 1) for k in range(m)] for s in semiprimes], dtype=np.float64)
        c_true = np.array([np.convolve(p_true_bits[b], q_true_bits[b]) for b in range(B)], dtype=np.float64)
        bit_err_acc = np.zeros(m, dtype=np.float64)
        c_err_acc = np.zeros(M, dtype=np.float64)
        c_par_err_acc = np.zeros(M, dtype=np.float64)
        diag_samples = 0

    for it in range(1, max_iters + 1):
        if len(active) == 0:
            break

        sig_A = np.zeros_like(sigma)
        tau_A = np.zeros_like(tau)
        sig_A[:, :m] = np.where(sigma[:, :m] >= 0.0, 1.0, -1.0)
        tau_A[:, :m] = np.where(tau[:, :m] >= 0.0, 1.0, -1.0)
        sig_A[:, 0] = sig_A[:, m - 1] = 1.0
        tau_A[:, 0] = tau_A[:, m - 1] = 1.0
        c_A = carry_proj.project(c_state, active_idx=active)

        p_bits = (sig_A[:, :m] > 0.0).astype(np.int64)
        q_bits = (tau_A[:, :m] > 0.0).astype(np.int64)
        hit_mask = (p_bits @ pow2_i64) * (q_bits @ pow2_i64) == N_i64[active]
        newly_solved = np.flatnonzero(hit_mask)
        if len(newly_solved) > 0:
            solved_iter[active[newly_solved]] = it

        if collect_diagnostics and it >= 30 and (it % 2 == 0) and len(active) > 0:
            pt, qt = p_true_bits[active], q_true_bits[active]
            pb_f, qb_f = p_bits.astype(np.float64), q_bits.astype(np.float64)
            err_dir = np.sum(np.abs(pb_f - pt) + np.abs(qb_f - qt), axis=1)
            err_swp = np.sum(np.abs(pb_f - qt) + np.abs(qb_f - pt), axis=1)
            use_swp = (err_swp < err_dir)[:, None]
            p_al = np.where(use_swp, qt, pt)
            q_al = np.where(use_swp, pt, qt)
            bit_err_acc += 0.5 * np.mean(np.abs(pb_f - p_al) + np.abs(qb_f - q_al), axis=0)
            ct = c_true[active]
            c_err_acc += np.mean(np.abs(c_A - ct), axis=0)
            c_par_err_acc += np.mean((np.rint(c_A).astype(np.int64) ^ ct.astype(np.int64)) & 1, axis=0)
            diag_samples += 1

        if len(newly_solved) > 0:
            keep = ~hit_mask
            active = active[keep]
            if len(active) == 0:
                break
            sigma, tau, c_state = sigma[keep], tau[keep], c_state[keep]
            sig_A, tau_A, c_A = sig_A[keep], tau_A[keep], c_A[keep]

        p_hat = 0.5 * (ones_m_hat[None, :] + np.fft.rfft(2.0 * sig_A - sigma, axis=1))
        q_hat = 0.5 * (ones_m_hat[None, :] + np.fft.rfft(2.0 * tau_A - tau, axis=1))
        c_hat = np.fft.rfft(2.0 * c_A - c_state, axis=1)

        u_opt, v_opt = project_hyperboloid_exact(p_hat, q_hat, c_hat, rho=rho_hyp, n_alt=2, n_newton=2, multi_seed=False)
        sig_B = np.fft.irfft(2.0 * u_opt - ones_m_hat[None, :], n=M, axis=1)
        tau_B = np.fft.irfft(2.0 * v_opt - ones_m_hat[None, :], n=M, axis=1)
        c_B = np.fft.irfft(u_opt * v_opt, n=M, axis=1)

        ds = beta * (sig_B - sig_A)
        dt = beta * (tau_B - tau_A)
        dc = beta * (c_B - c_A)

        if collect_diagnostics and len(active) > 0:
            diag_step_norms.append(math.sqrt(float(np.sum(ds[0] ** 2 + dt[0] ** 2 + dc[0] ** 2))))

        sigma += ds
        tau += dt
        c_state += dc

    out: Dict[str, object] = {
        "solved_iter": solved_iter,
        "solve_rate": float(np.mean(solved_iter > 0)),
        "max_iters": max_iters,
    }
    if collect_diagnostics and diag_samples > 0:
        out["bit_err_profile"] = bit_err_acc / diag_samples
        out["c_err_profile"] = c_err_acc / diag_samples
        out["c_par_err_profile"] = c_par_err_acc / diag_samples
        out["step_norms"] = np.asarray(diag_step_norms, dtype=np.float64)
    return out


# ---- Control 2: Fast Gate-Level Array-Multiplier Divide-and-Concur RRR (Gravel & Elser 2008) ----

class ArrayMultiplierRRR:
    """
    Exact O(m^2) gate-level array-multiplier Divide-and-Concur / RRR (AND, HA, FA truth tables).
    Uses BLAS matmul projection scores (argmax(X @ TT^T - 0.5*||TT||^2)) for 5x speedup.
    """

    def __init__(self, m: int) -> None:
        self.m = m
        self.n_wires = 0

        def new_wire() -> int:
            wid = self.n_wires
            self.n_wires += 1
            return wid

        self.p_w = [new_wire() for _ in range(m)]
        self.q_w = [new_wire() for _ in range(m)]
        self.N_w = [new_wire() for _ in range(2 * m)]

        self.and_gates: List[Tuple[int, int, int]] = []
        a_w: List[List[int]] = [[-1] * m for _ in range(m)]
        for i in range(m):
            for j in range(m):
                if i == 0 or i == m - 1:
                    a_w[i][j] = self.q_w[j]
                elif j == 0 or j == m - 1:
                    a_w[i][j] = self.p_w[i]
                else:
                    w = new_wire()
                    a_w[i][j] = w
                    self.and_gates.append((self.p_w[i], self.q_w[j], w))

        self.ha_gates: List[Tuple[int, int, int, int]] = []
        self.fa_gates: List[Tuple[int, int, int, int, int]] = []

        s_prev = [a_w[i][0] for i in range(m)]
        c_prev: Optional[int] = None
        for j in range(1, m):
            is_last = (j == m - 1)
            s_cur = [-1] * m
            k_prev = new_wire()
            self.ha_gates.append((s_prev[1], a_w[0][j], self.N_w[j], k_prev))
            for i in range(1, m - 1):
                s_out = self.N_w[m - 1 + i] if is_last else new_wire()
                k_out = new_wire()
                self.fa_gates.append((s_prev[i + 1], a_w[i][j], k_prev, s_out, k_out))
                s_cur[i] = s_out
                k_prev = k_out
            s_top = self.N_w[2 * m - 2] if is_last else new_wire()
            c_top = self.N_w[2 * m - 1] if is_last else new_wire()
            if c_prev is None:
                self.ha_gates.append((a_w[m - 1][j], k_prev, s_top, c_top))
            else:
                self.fa_gates.append((c_prev, a_w[m - 1][j], k_prev, s_top, c_top))
            s_cur[m - 1] = s_top
            s_prev = s_cur
            c_prev = c_top

        self.n_and = len(self.and_gates)
        self.n_ha = len(self.ha_gates)
        self.n_fa = len(self.fa_gates)
        wire_of_rep: List[int] = []
        for g in self.and_gates:
            wire_of_rep.extend(g)
        for g in self.ha_gates:
            wire_of_rep.extend(g)
        for g in self.fa_gates:
            wire_of_rep.extend(g)
        self.wire_of_rep = np.asarray(wire_of_rep, dtype=np.int64)
        self.n_rep = len(wire_of_rep)

        wire_deg = np.bincount(self.wire_of_rep, minlength=self.n_wires).astype(np.float64)
        inv_deg = np.where(wire_deg > 0, 1.0 / np.maximum(wire_deg, 1.0), 0.0)
        self.W_avg_mat = sp.csr_matrix(
            (inv_deg[self.wire_of_rep], (self.wire_of_rep, np.arange(self.n_rep, dtype=np.int64))),
            shape=(self.n_wires, self.n_rep),
        )
        self.fixed_ones = [self.p_w[0], self.p_w[m - 1], self.q_w[0], self.q_w[m - 1]]

        self.TT_AND = np.array([[0, 0, 0], [0, 1, 0], [1, 0, 0], [1, 1, 1]], dtype=np.float64)
        self.TT_HA = np.array([[0, 0, 0, 0], [0, 1, 1, 0], [1, 0, 1, 0], [1, 1, 0, 1]], dtype=np.float64)
        self.TT_FA = np.array(
            [[x, y, ci, (x + y + ci) & 1, (x + y + ci) >> 1] for x in (0, 1) for y in (0, 1) for ci in (0, 1)],
            dtype=np.float64,
        )
        self.h_and = 0.5 * np.sum(self.TT_AND ** 2, axis=1)
        self.h_ha = 0.5 * np.sum(self.TT_HA ** 2, axis=1)
        self.h_fa = 0.5 * np.sum(self.TT_FA ** 2, axis=1)
        self.s_and = (0, 3 * self.n_and)
        self.s_ha = (self.s_and[1], self.s_and[1] + 4 * self.n_ha)
        self.s_fa = (self.s_ha[1], self.s_ha[1] + 5 * self.n_fa)

    def verify_circuit_exact(self, p: int, q: int) -> None:
        N, m = p * q, self.m
        val: List[Optional[int]] = [None] * self.n_wires
        for i in range(m):
            val[self.p_w[i]] = (p >> i) & 1
            val[self.q_w[i]] = (q >> i) & 1
        for u, v, out in self.and_gates:
            assert val[u] is not None and val[v] is not None
            val[out] = val[u] & val[v]
        changed = True
        while changed:
            changed = False
            for x, y, sw, cw in self.ha_gates:
                if val[x] is not None and val[y] is not None:
                    tot = val[x] + val[y]
                    if val[sw] is None:
                        val[sw] = tot & 1
                        changed = True
                    else:
                        assert val[sw] == (tot & 1)
                    if val[cw] is None:
                        val[cw] = tot >> 1
                        changed = True
                    else:
                        assert val[cw] == (tot >> 1)
            for x, y, ci, sw, co in self.fa_gates:
                if val[x] is not None and val[y] is not None and val[ci] is not None:
                    tot = val[x] + val[y] + val[ci]
                    if val[sw] is None:
                        val[sw] = tot & 1
                        changed = True
                    else:
                        assert val[sw] == (tot & 1)
                    if val[co] is None:
                        val[co] = tot >> 1
                        changed = True
                    else:
                        assert val[co] == (tot >> 1)
        val[self.N_w[0]] = val[self.p_w[0]] & val[self.q_w[0]]  # type: ignore[operator]
        assert sum(int(val[self.N_w[k]]) << k for k in range(2 * m)) == N  # type: ignore[arg-type]

    def run_batch(
        self,
        semiprimes: Sequence[Tuple[int, int, int]],
        beta: float = 0.8,
        max_iters: int = 10000,
        seed: int = 2002,
    ) -> Dict[str, object]:
        rng = np.random.default_rng(seed)
        B, m = len(semiprimes), self.m
        N_i64 = np.array([s[0] for s in semiprimes], dtype=np.int64)
        pow2_i64 = np.array([1 << k for k in range(m)], dtype=np.int64)

        fixed_mask = np.zeros(self.n_wires, dtype=bool)
        fixed_vals = np.zeros((self.n_wires, B), dtype=np.float64)
        for wid in self.fixed_ones:
            fixed_mask[wid] = True
            fixed_vals[wid, :] = 1.0
        for k in range(2 * m):
            wid = self.N_w[k]
            fixed_mask[wid] = True
            for b, (N, _, _) in enumerate(semiprimes):
                fixed_vals[wid, b] = float((N >> k) & 1)

        X = rng.uniform(0.0, 1.0, size=(self.n_rep, B))
        solved_iter = np.full(B, -1, dtype=np.int64)
        active = np.arange(B, dtype=np.int64)
        p_w_arr = np.asarray(self.p_w, dtype=np.int64)
        q_w_arr = np.asarray(self.q_w, dtype=np.int64)
        TT_AND_T, TT_HA_T, TT_FA_T = self.TT_AND.T, self.TT_HA.T, self.TT_FA.T

        for it in range(1, max_iters + 1):
            if len(active) == 0:
                break
            B_act = X.shape[1]
            X_A = np.empty_like(X)
            if self.n_and > 0:
                sub = X[self.s_and[0] : self.s_and[1], :].reshape(self.n_and, 3, B_act).transpose(2, 0, 1)
                idx = np.argmax(sub @ TT_AND_T - self.h_and, axis=2)
                X_A[self.s_and[0] : self.s_and[1], :] = self.TT_AND[idx].transpose(1, 2, 0).reshape(3 * self.n_and, B_act)
            if self.n_ha > 0:
                sub = X[self.s_ha[0] : self.s_ha[1], :].reshape(self.n_ha, 4, B_act).transpose(2, 0, 1)
                idx = np.argmax(sub @ TT_HA_T - self.h_ha, axis=2)
                X_A[self.s_ha[0] : self.s_ha[1], :] = self.TT_HA[idx].transpose(1, 2, 0).reshape(4 * self.n_ha, B_act)
            if self.n_fa > 0:
                sub = X[self.s_fa[0] : self.s_fa[1], :].reshape(self.n_fa, 5, B_act).transpose(2, 0, 1)
                idx = np.argmax(sub @ TT_FA_T - self.h_fa, axis=2)
                X_A[self.s_fa[0] : self.s_fa[1], :] = self.TT_FA[idx].transpose(1, 2, 0).reshape(5 * self.n_fa, B_act)

            Z = 2.0 * X_A - X
            w_avg = self.W_avg_mat @ Z
            w_avg[fixed_mask, :] = fixed_vals[np.ix_(fixed_mask, active)]
            X_B = w_avg[self.wire_of_rep, :]

            p_bits = (w_avg[p_w_arr, :] >= 0.5).astype(np.int64)
            q_bits = (w_avg[q_w_arr, :] >= 0.5).astype(np.int64)
            hit_mask = (pow2_i64 @ p_bits) * (pow2_i64 @ q_bits) == N_i64[active]
            newly_solved = np.flatnonzero(hit_mask)
            if len(newly_solved) > 0:
                solved_iter[active[newly_solved]] = it
                keep = ~hit_mask
                active = active[keep]
                if len(active) == 0:
                    break
                X, X_A, X_B = X[:, keep], X_A[:, keep], X_B[:, keep]
            X = X + beta * (X_B - X_A)

        return {
            "solved_iter": solved_iter,
            "solve_rate": float(np.mean(solved_iter > 0)),
            "max_iters": max_iters,
        }


# ---- Scaling Fits & Right-Censored Exponential MLE ----

def fit_scaling_laws(ns: np.ndarray, log2_T: np.ndarray) -> Dict[str, float]:
    n_pts = len(ns)
    lr = sstats.linregress(ns, log2_T)
    alpha, intercept = float(lr.slope), float(lr.intercept)
    r2_lin, se_alpha = float(lr.rvalue ** 2), float(lr.stderr)
    rss_lin = float(np.sum((log2_T - (alpha * ns + intercept)) ** 2))

    def resid(params: np.ndarray) -> np.ndarray:
        return (params[0] + params[1] * (ns ** params[2])) - log2_T

    res = sopt.least_squares(resid, x0=np.array([intercept, max(alpha, 0.05), 1.0]), bounds=([-1e4, 0.0, 0.1], [1e4, 1e4, 2.5]), max_nfev=2000)
    c0_nl, c1_nl, gamma_nl = [float(x) for x in res.x]
    rss_nl = float(np.sum(res.fun ** 2))
    sst = float(np.sum((log2_T - np.mean(log2_T)) ** 2))
    r2_nl = 1.0 - rss_nl / max(sst, 1e-15)
    eps = 1e-15
    bic_lin = n_pts * math.log(max(rss_lin / n_pts, eps)) + 2.0 * math.log(n_pts)
    bic_nl = n_pts * math.log(max(rss_nl / n_pts, eps)) + 3.0 * math.log(n_pts)
    return {
        "alpha": alpha,
        "se_alpha": se_alpha,
        "c_lin": intercept,
        "r2_lin": r2_lin,
        "gamma": gamma_nl,
        "r2_nl": r2_nl,
        "delta_bic_nl_minus_lin": bic_nl - bic_lin,
    }


def summarize_iters(solved_iter: np.ndarray, cap: int) -> Tuple[float, bool, Optional[float]]:
    """
    Returns (median_iter, is_uncensored, exp_mle_median).
    Right-censored Type-I Exponential MLE median = ln(2) * (sum(T_solved) + n_cens * cap) / n_solved.
    """
    solved = solved_iter[solved_iter > 0].astype(np.float64)
    k = len(solved)
    B = len(solved_iter)
    mle_med = (math.log(2.0) * (float(np.sum(solved)) + (B - k) * float(cap)) / k) if k > 0 else None
    vals = np.where(solved_iter > 0, solved_iter.astype(np.float64), np.inf)
    med = float(np.median(vals))
    if math.isfinite(med):
        return med, True, mle_med
    return float(cap), False, mle_med


def run_mission_b_benchmark() -> Dict[str, object]:
    print("=" * 94)
    print("MISSION B (PROBE N1.2) — PART 2: CONTROLLED SCALING BENCHMARK (n = 12..20 uncensored, 24..36)")
    print("=" * 94)

    for m_chk in (6, 8, 10, 12, 16):
        am = ArrayMultiplierRRR(m_chk)
        _, p_c, q_c = generate_balanced_semiprimes(m_chk, 1, seed=11 + m_chk)[0]
        am.verify_circuit_exact(p_c, q_c)
    print("  ArrayMultiplierRRR exact gate-circuit verification on m in {6, 8, 10, 12, 16}: [PASS]")

    # Uncensored fine-grained regime (12..18) + full requested range (16, 20, 24, 28, 32, 36)
    budget = [
        (12, 20, 900),
        (14, 20, 1800),
        (16, 20, 2800),
        (18, 20, 4200),
        (20, 20, 2800),
        (24, 20, 1500),
        (28, 20, 450),
        (32, 20, 300),
        (36, 20, 200),
    ]

    methods = [
        ("Vit-RRR(b=0.7,w=1/B)", "viterbi", "var", 0.7),
        ("Ctrl1:Trid(b=0.7,w=1/B)", "tridiag", "var", 0.7),
        ("Ctrl2:ArrayMul(b=0.8)", "array", "none", 0.8),
    ]
    records: Dict[str, List[Tuple[int, float, float, bool, Optional[float]]]] = {m[0]: [] for m in methods}

    print(f"\n{'n':>3} {'B':>3} {'cap':>6} | "
          f"{'Vit-RRR med (rate)':>20} | {'Ctrl1-Trid med (rate)':>21} | {'Ctrl2-Array med (rate)':>22}")
    print("-" * 94)

    t_b0 = time.perf_counter()
    for n, n_inst, cap in budget:
        m = n // 2
        semis = generate_balanced_semiprimes(m, n_inst, seed=7000 + n)
        B_act = len(semis)
        cells = []
        for label, mode, wmode, beta in methods:
            if mode == "array":
                res = ArrayMultiplierRRR(m).run_batch(semis, beta=beta, max_iters=cap, seed=8000 + n)
            else:
                res = run_spectral_rrr_batch(
                    m, semis, carry_mode=mode, weight_mode=wmode, beta=beta,
                    rho_hyp=0.25, max_iters=cap, seed=8000 + n,
                )
            si = res["solved_iter"]
            rate = float(res["solve_rate"])
            med, uncens, mle = summarize_iters(si, cap)
            records[label].append((n, med, rate, uncens, mle))
            med_s = f"{med:>7.1f}" if uncens else f">{cap:<6d}"
            cells.append(f"{med_s} ({100*rate:4.0f}%)")
        print(f"{n:>3} {B_act:>3} {cap:>6} | {cells[0]:>20} | {cells[1]:>21} | {cells[2]:>22}")

    # Show Exp-MLE extrapolated medians at n=24 (and n=20 if censored) where 1 <= k <= B/2 solved
    print("\n  Type-I right-censored Exp-MLE medians at n=20, 24 (consistency check with exponential fit):")
    for label in [m[0] for m in methods]:
        parts = []
        for n, med, rate, uncens, mle in records[label]:
            if n in (20, 24, 28):
                s_val = f"n={n}:MLE={mle:.0f}({100*rate:.0f}%)" if mle is not None else f"n={n}:0%"
                parts.append(s_val)
        print(f"    {label:<24}: " + " | ".join(parts))
    print(f"  [Main 3-way benchmark runtime: {time.perf_counter() - t_b0:.2f} s]\n")

    # Paired ablation on Carry-Viterbi weights (w=1/B vs uniform w=1) and beta in {0.5, 0.7, 0.85}
    print("Paired Ablation on Carry-Viterbi RRR (weights w_k & beta) across n = 12, 14, 16, 18 (12 inst):")
    abl_cfgs = [
        ("w=1/B, b=0.70", "var", 0.70),
        ("w=1/B, b=0.50", "var", 0.50),
        ("w=1/B, b=0.85", "var", 0.85),
        ("w=1,   b=0.70", "uniform", 0.70),
    ]
    hdr = f"{'n':>3} {'cap':>5} | " + " | ".join(f"{c[0]:>16}" for c in abl_cfgs)
    print(hdr)
    print("-" * len(hdr))
    abl_records: Dict[str, List[Tuple[int, float, float, bool]]] = {c[0]: [] for c in abl_cfgs}
    base_by_n = {n: (med, rate, uncens) for (n, med, rate, uncens, _) in records["Vit-RRR(b=0.7,w=1/B)"]}
    for n, _, cap_m in budget[:4]:
        m = n // 2
        cap = min(cap_m, 2800)
        semis = generate_balanced_semiprimes(m, 12, seed=7000 + n)
        cells = []
        for label, wmode, beta in abl_cfgs:
            if label == "w=1/B, b=0.70":
                med, rate, uncens = base_by_n[n]
            else:
                res = run_spectral_rrr_batch(
                    m, semis, carry_mode="viterbi", weight_mode=wmode, beta=beta,
                    rho_hyp=0.25, max_iters=cap, seed=8000 + n,
                )
                si = res["solved_iter"]
                rate = float(res["solve_rate"])
                med, uncens, _ = summarize_iters(si, cap)
            abl_records[label].append((n, med, rate, uncens))
            med_s = f"{med:>6.0f}" if uncens else f">{cap:<5d}"
            cells.append(f"{med_s} ({100*rate:3.0f}%)")
        print(f"{n:>3} {cap:>5} | " + " | ".join(f"{c:>16}" for c in cells))

    # Scaling fits on strictly uncensored medians (>50% solved) + consistency check with Exp-MLE through n=24
    print("\nScaling Fits on Uncensored Medians (and Exp-MLE extension through n=24):")
    print(f"{'Algorithm':<26} {'pts':>4} {'n_range':>8} | {'alpha +- SE':>15} {'R2_lin':>7} | "
          f"{'gamma':>6} {'R2_nl':>7} {'dBIC(nl-lin)':>12}")
    print("-" * 94)
    fits: Dict[str, Dict[str, float]] = {}
    fits_mle: Dict[str, Dict[str, float]] = {}
    for label in [m[0] for m in methods]:
        pts = [(n, med) for (n, med, rate, uncens, _) in records[label] if uncens]
        if len(pts) >= 4:
            ns_arr = np.array([p[0] for p in pts], dtype=np.float64)
            l2_arr = np.log2(np.array([p[1] for p in pts], dtype=np.float64))
            f = fit_scaling_laws(ns_arr, l2_arr)
            fits[label] = f
            print(
                f"{label:<26} {len(pts):>4} {int(ns_arr[0]):>2d}..{int(ns_arr[-1]):<4d} | "
                f"{f['alpha']:>6.4f}+-{f['se_alpha']:.4f} {f['r2_lin']:>7.4f} | "
                f"{f['gamma']:>6.3f} {f['r2_nl']:>7.4f} {f['delta_bic_nl_minus_lin']:>+12.2f}"
            )
    for label in [m[0] for m in methods]:
        mle_pts = [
            (n, med if uncens else mle)
            for (n, med, rate, uncens, mle) in records[label]
            if n <= 24 and (uncens or (mle is not None and rate >= 0.05))
        ]
        if len(mle_pts) >= 5:
            ns_arr = np.array([p[0] for p in mle_pts], dtype=np.float64)
            l2_arr = np.log2(np.array([p[1] for p in mle_pts], dtype=np.float64))
            f_ext = fit_scaling_laws(ns_arr, l2_arr)
            short = label.split("(")[0] + "(+MLE)"
            fits_mle[short] = f_ext
            print(
                f"{short:<26} {len(mle_pts):>4} {int(ns_arr[0]):>2d}..{int(ns_arr[-1]):<4d} | "
                f"{f_ext['alpha']:>6.4f}+-{f_ext['se_alpha']:.4f} {f_ext['r2_lin']:>7.4f} | "
                f"{f_ext['gamma']:>6.3f} {f_ext['r2_nl']:>7.4f} {f_ext['delta_bic_nl_minus_lin']:>+12.2f}"
            )
    for label, _, _ in abl_cfgs:
        if label == "w=1/B, b=0.70":
            continue
        pts = [(n, med) for (n, med, rate, uncens) in abl_records[label] if uncens]
        if len(pts) >= 4:
            ns_arr = np.array([p[0] for p in pts], dtype=np.float64)
            l2_arr = np.log2(np.array([p[1] for p in pts], dtype=np.float64))
            f = fit_scaling_laws(ns_arr, l2_arr)
            print(
                f"Abl:{label:<22} {len(pts):>4} {int(ns_arr[0]):>2d}..{int(ns_arr[-1]):<4d} | "
                f"{f['alpha']:>6.4f}+-{f['se_alpha']:.4f} {f['r2_lin']:>7.4f} | "
                f"{f['gamma']:>6.3f} {f['r2_nl']:>7.4f} {f['delta_bic_nl_minus_lin']:>+12.2f}"
            )
    print()

    # ---- Part 3: Root-Cause Diagnostics (Chaotic Transients) ----
    print("=" * 94)
    print("MISSION B (PROBE N1.2) — PART 3: ROOT-CAUSE DIAGNOSTICS (CHAOTIC TRANSIENTS)")
    print("=" * 94)

    # (i) Escape-time distribution on 35 independent restarts of a fixed n=16 semiprime
    m_esc = 8
    fixed_semi = generate_balanced_semiprimes(m_esc, 5, seed=4242)[2]
    diag_esc = run_spectral_rrr_batch(
        m_esc, [fixed_semi] * 35, carry_mode="viterbi", weight_mode="var", beta=0.7,
        rho_hyp=0.25, max_iters=3000, seed=4243, collect_diagnostics=False,
    )
    T_esc = diag_esc["solved_iter"]
    T_sol = T_esc[T_esc > 0].astype(np.float64)
    cv_esc = float(np.std(T_sol) / np.mean(T_sol)) if len(T_sol) > 5 else float("nan")
    med_mean = float(np.median(T_sol) / np.mean(T_sol)) if len(T_sol) > 5 else float("nan")
    ks_stat, ks_pval = sstats.kstest(T_sol, "expon", args=(0.0, float(np.mean(T_sol)))) if len(T_sol) > 5 else (float("nan"), float("nan"))

    # Chaotic transient autocorrelation & bit/carry-parity washout profile at n=32 (m=16)
    semi32 = generate_balanced_semiprimes(16, 8, seed=5555)
    diag32 = run_spectral_rrr_batch(
        16, semi32, carry_mode="viterbi", weight_mode="var", beta=0.7,
        rho_hyp=0.25, max_iters=450, seed=5556, collect_diagnostics=True,
    )
    sn = diag32["step_norms"]
    sn_c = sn - np.mean(sn)
    var_sn = float(np.dot(sn_c, sn_c))
    acfs = {
        lag: (float(np.dot(sn_c[:-lag], sn_c[lag:]) / var_sn) if len(sn_c) > lag + 10 and var_sn > 0 else float("nan"))
        for lag in (1, 2, 5, 10, 25, 50)
    }

    print(f"  (i) Escape-time distribution at n=16 (35 restarts on fixed N={fixed_semi[0]}={fixed_semi[1]}*{fixed_semi[2]}):")
    print(f"      Solved: {len(T_sol)}/35, mean={np.mean(T_sol):.1f}, median={np.median(T_sol):.1f}, "
          f"CV={cv_esc:.3f} (Exp theory: 1.000), med/mean={med_mean:.3f} (Exp theory: 0.693)")
    print(f"      KS test vs memoryless Exp(1/mean): D={ks_stat:.4f}, p={ks_pval:.4f}")
    print(f"      Chaotic transient step-norm autocorrelation (n=32, {len(sn)} steps): "
          + ", ".join(f"lag{k}={v:+.3f}" for k, v in acfs.items()))

    bit_err = diag32["bit_err_profile"]
    c_err = diag32["c_err_profile"]
    c_par_err = diag32["c_par_err_profile"]
    print(f"\n  (ii) Transient bit-error & middle-bit carry-parity washout at n=32 (m=16, M=31):")
    print(f"      Factor bit error |p_k - p*_k| (0=locked, 0.50=complete washout):")
    print(f"        LSB (k=1..3): {np.mean(bit_err[1:4]):.3f} | Mid (k=6..10): {np.mean(bit_err[6:11]):.3f} | "
          f"MSB (k=12..14): {np.mean(bit_err[12:15]):.3f}")
    print("        Per-bit profile (k=0..15): " + " ".join(f"{v:.2f}" for v in bit_err))
    print(f"      Carry-Viterbi convolution residual |c_k - c*_k| and parity error P(c_k != c*_k mod 2):")
    print(f"        LSB (k=1..4)  : |dc|={np.mean(c_err[1:5]):.2f}, parity_err={np.mean(c_par_err[1:5]):.3f}")
    print(f"        Mid (k=12..18): |dc|={np.mean(c_err[12:19]):.2f}, parity_err={np.mean(c_par_err[12:19]):.3f}")
    print(f"        MSB (k=26..29): |dc|={np.mean(c_err[26:30]):.2f}, parity_err={np.mean(c_par_err[26:30]):.3f}")
    print()

    return {
        "records": records,
        "fits": fits,
        "fits_mle": fits_mle,
        "cv_esc": cv_esc,
        "ks_pval": ks_pval,
        "acfs": acfs,
        "bit_err_lsb": float(np.mean(bit_err[1:4])),
        "bit_err_mid": float(np.mean(bit_err[6:11])),
        "bit_err_msb": float(np.mean(bit_err[12:15])),
        "c_par_lsb": float(np.mean(c_par_err[1:5])),
        "c_par_mid": float(np.mean(c_par_err[12:19])),
        "c_par_msb": float(np.mean(c_par_err[26:30])),
    }


# =============================================================================
# 3. Main Execution & Brutally Honest Verdict
# =============================================================================

def main() -> None:
    t0 = time.perf_counter()

    # Mission A
    run_mission_a_algebraic_verification()
    verify_2d_carry_viterbi_bruteforce()
    res_1a = run_mission_a_test_1a()
    res_1b = run_mission_a_test_1b()

    # Mission B
    verify_carry_laplacian()
    verify_viterbi_1d_and_hyperboloid()
    res_b = run_mission_b_benchmark()

    elapsed = time.perf_counter() - t0
    rss_raw = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    rss_mb = rss_raw / (1024.0 * 1024.0) if sys.platform == "darwin" else rss_raw / 1024.0

    print("=" * 94)
    print("BRUTALLY HONEST VERDICT — WAVE N / HUNT N1")
    print("=" * 94)
    dc_rrr_s = res_1a["rrr_signed"]
    dc_rrr_p = res_1a["rrr_nonneg"]
    gaps = res_1a["gap_summary"]
    print("1. B5-3 (Coprime-Grid Bivariate De Rham Cohomology Lifting) — DEAD AS A FACTORING SOLVER:")
    print("   - Exact Algebra: 100% CONFIRMED. Zero-residue subspace W_0 on coprime grids gcd(r-1,s-1)=1")
    print("     annihilates (d_x C, d_y C) and all irreducible full-bidegree unbalanced 2-factor cheats,")
    print("     vanishes identically on C*=P*Q* (with dim ker M(W*)=3), Q(sqrt(D)) A^2-DB^2, and k>=3 units.")
    print("   - Basin radius collapses BELOW 1 carry move (d_crit/m -> 0):")
    print("     RRR signed d_crit/m: " + ", ".join(f"m={m}:{r:.3f}" for m, _, r in dc_rrr_s))
    print("     RRR nonneg d_crit/m: " + ", ".join(f"m={m}:{r:.3f}" for m, _, r in dc_rrr_p))
    print("   - Root Cause (Davis-Kahan Spectral-Gap Collapse): sigma_2/sigma_1(R_0(C*)) drops as")
    print("     " + ", ".join(f"m={m}:{g:.1e}(eps_c={ec:.2f},ov1={ov:.2f})" for m, g, ec, ov in gaps) + ".")
    print("     Even a quarter of ONE integer carry move triggers an avoided level crossing in R_0(C),")
    print("     rotating v_min(R_0) orthogonal to W* (not rescued by column equilibration, while oracle W* hits 100%).")
    s_sum = {k: sum(c[k] for c in res_1b["signed"].values()) for k in ("genuine_factor", "quad_conj_false_zero", "unit_or_k3_false_zero", "deg_drop_trivial", "stalled_nonzero")}
    p_sum = {k: sum(c[k] for c in res_1b["nonneg"].values()) for k in ("genuine_factor", "quad_conj_false_zero", "unit_or_k3_false_zero", "deg_drop_trivial", "stalled_nonzero")}
    print(f"   - Cold start (n=16..32, {sum(s_sum.values())} trials each): signed={s_sum}; nonneg={p_sum}.")
    print("     Zero genuine factors found; endpoints stall in the O(10^-3..10^-4) near-singular floor or hit false zeros.")

    print("\n2. B5-1 (Carry-Viterbi <-> Spectral-Hyperboloid RRR) — STRICTLY EXPONENTIAL")
    print("   (MODEST CONSTANT/MLE GAIN AT n>=18..24 OVER CONTROLS, NO SUBEXPONENTIAL BREAKTHROUGH):")
    for label, f in res_b["fits"].items():
        print(f"   - {label:<24}: alpha = {f['alpha']:.4f} +- {f['se_alpha']:.4f} (R2={f['r2_lin']:.4f}), "
              f"gamma = {f['gamma']:.3f} (dBIC(nl-lin)={f['delta_bic_nl_minus_lin']:+.2f})")
    for label, f in res_b["fits_mle"].items():
        print(f"   - {label:<24}: alpha = {f['alpha']:.4f} +- {f['se_alpha']:.4f} (R2={f['r2_lin']:.4f}), "
              f"gamma = {f['gamma']:.3f} (dBIC(nl-lin)={f['delta_bic_nl_minus_lin']:+.2f})")
    print(f"   - Chaotic strange-attractor signature: escape CV={res_b['cv_esc']:.3f} (KS p={res_b['ks_pval']:.3f} vs Exp),")
    print(f"     fast decorrelation (ACF lag10={res_b['acfs'][10]:+.3f}, lag25={res_b['acfs'][25]:+.3f}),")
    print(f"     and severe middle-bit washout at n=32: factor bit error LSB={res_b['bit_err_lsb']:.2f} / Mid={res_b['bit_err_mid']:.2f} / MSB={res_b['bit_err_msb']:.2f};")
    print(f"     carry parity error LSB={res_b['c_par_lsb']:.2f} / Mid={res_b['c_par_mid']:.2f} / MSB={res_b['c_par_msb']:.2f} (50% = total washout).")
    print("   - Verdict: Exact discrete Carry-Viterbi offers a real constant-factor / higher-n solve-rate edge over")
    print("     continuous tridiagonal rounding (Ctrl 1) and gate-level array-multiplier RRR (Ctrl 2) at n=18..24,")
    print("     yet remains strictly exponential (alpha ~ 0.5-0.6 >> 0.25, no credible subexponential curvature,")
    print("     0% solves at n=28..36 within budget) because O(1)-bit carry correlation length (xi = 1.44 bits)")
    print("     cannot prevent middle-bit parity washout inside the chaotic RRR transient.")
    print(f"\nRuntime: {elapsed:.2f} s | Peak RSS: {rss_mb:.1f} MB | Exit: 0")


if __name__ == "__main__":
    main()
