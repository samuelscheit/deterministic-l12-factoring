#!/usr/bin/env python3
"""
Prime-Root Math Systems — Direction 1:
Geometry, Spectral Dynamics, and Tropical-to-Arithmetic Deformation of the +1 Flow
on the Prime Lattice P = bigoplus_{p prime} Z_{>=0} e_p.

Self-contained computational and symbolic verification script covering:
  Mission 1: Orthogonal-Jump Geometry & Størmer Smooth-Slice Graphs G_B
  Mission 2: Exact Transfer Operator & Markov Spectrum of +1 (and +k) on Prime Coordinates
  Mission 3: Deformed Prime-Space Addition (Tropical beta=inf to Arithmetic beta=1)
  Mission 4: ABC Quality as Geometric Curvature of the +1 Flow

Runs in a few seconds; exits 0 with all exact mathematical assertions verified.
"""

from __future__ import annotations

import math
import time
from collections import Counter
from typing import Dict, List, Sequence, Tuple

import numpy as np
from scipy import integrate, linalg, optimize, special


# =============================================================================
# Core Prime-Lattice Utilities & Fast Sieve up to N = 1,000,000
# =============================================================================

N_MAX = 1_000_000


def build_prime_lattice_arrays(n_max: int) -> Dict[str, np.ndarray]:
    """
    Build exact prime-lattice invariants for every integer 1 <= n <= n_max + 1:
      - spf[n]: smallest prime factor
      - omega[n]: |supp(n)| = number of distinct prime factors
      - Omega[n]: ||n||_1 = total prime multiplicity
      - l2_sq[n]: ||n||_2^2 = sum_p v_p(n)^2
      - rad[n]: radical(n) = prod_{p | n} p
      - log_n[n]: ||n||_log = ln(n)
      - log_rad[n]: ||n||_rad = ln(rad(n))
    """
    size = n_max + 2
    spf = np.arange(size, dtype=np.int32)
    spf[0] = 0
    spf[1] = 1
    limit = math.isqrt(size - 1)
    for i in range(2, limit + 1):
        if spf[i] == i:
            spf[i * i :: i] = np.minimum(spf[i * i :: i], i)

    omega = np.zeros(size, dtype=np.int32)
    Omega = np.zeros(size, dtype=np.int32)
    l2_sq = np.zeros(size, dtype=np.int32)
    rad = np.ones(size, dtype=np.int64)

    # Purely vectorized prime-power accumulation over all primes p <= n_max + 1
    primes = np.nonzero(spf == np.arange(size, dtype=np.int32))[0]
    primes = primes[primes >= 2]

    for p_np in primes:
        p = int(p_np)
        omega[p::p] += 1
        rad[p::p] *= p
        pk = p
        k = 1
        while pk < size:
            Omega[pk::pk] += 1
            l2_sq[pk::pk] += 2 * k - 1  # sum_{j=1}^m (2j-1) = m^2
            pk *= p
            k += 1

    idx = np.arange(size, dtype=np.float64)
    log_n = np.zeros(size, dtype=np.float64)
    log_n[1:] = np.log(idx[1:])
    log_rad = np.log(rad.astype(np.float64))

    return {
        "spf": spf,
        "primes": primes,
        "omega": omega,
        "Omega": Omega,
        "l2_sq": l2_sq,
        "rad": rad,
        "log_n": log_n,
        "log_rad": log_rad,
    }


def factorize_int(n: int) -> Dict[int, int]:
    """Exact prime factorization of a positive Python int -> prime-lattice vector dict."""
    assert n >= 1
    vec: Dict[int, int] = {}
    d = 2
    while d * d <= n:
        if n % d == 0:
            e = 0
            while n % d == 0:
                n //= d
                e += 1
            vec[d] = e
        d = 3 if d == 2 else d + 2
    if n > 1:
        vec[n] = vec.get(n, 0) + 1
    return vec


def factorize_spf(n: int, spf: np.ndarray) -> Dict[int, int]:
    """O(log n) prime factorization using precomputed SPF table."""
    vec: Dict[int, int] = {}
    while n > 1:
        p = int(spf[n])
        e = 0
        while n % p == 0:
            n //= p
            e += 1
        vec[p] = e
    return vec


def vec_to_int(v: Dict[int, int]) -> int:
    res = 1
    for p, e in v.items():
        if e > 0:
            res *= p**e
    return res


def vec_inner(u: Dict[int, int], v: Dict[int, int]) -> int:
    if len(u) > len(v):
        u, v = v, u
    return sum(e * v.get(p, 0) for p, e in u.items())


def vec_min(u: Dict[int, int], v: Dict[int, int]) -> Dict[int, int]:
    if len(u) > len(v):
        u, v = v, u
    return {p: min(e, v[p]) for p, e in u.items() if p in v and min(e, v[p]) > 0}


def vec_max(u: Dict[int, int], v: Dict[int, int]) -> Dict[int, int]:
    out = dict(u)
    for p, e in v.items():
        out[p] = max(out.get(p, 0), e)
    return {p: e for p, e in out.items() if e > 0}


def vec_add(u: Dict[int, int], v: Dict[int, int]) -> Dict[int, int]:
    out = dict(u)
    for p, e in v.items():
        nv = out.get(p, 0) + e
        if nv:
            out[p] = nv
        elif p in out:
            del out[p]
    return out


def vec_sub(u: Dict[int, int], v: Dict[int, int]) -> Dict[int, int]:
    out = dict(u)
    for p, e in v.items():
        nv = out.get(p, 0) - e
        assert nv >= 0, f"Negative coordinate at prime {p}"
        if nv > 0:
            out[p] = nv
        elif p in out:
            del out[p]
    return out


def d_rad_exact(a: int, b: int) -> float:
    """Exact radical metric d_rad(a, b) = ln rad(lcm(a,b) / gcd(a,b)) = sum_{v_p(a)!=v_p(b)} ln p."""
    g = math.gcd(a, b)
    q = (a // g) * (b // g)  # = lcm(a,b) / gcd(a,b)
    # Wait: CAREFUL! lcm(a,b)/gcd(a,b) = (a/g)*(b/g) ALWAYS!
    # Check: v_p((a/g)(b/g)) = (v_p(a)-min) + (v_p(b)-min) = |v_p(a)-v_p(b)|!
    fac = factorize_int(q)
    return sum(math.log(p) for p in fac)


def format_factorization(vec: Dict[int, int]) -> str:
    if not vec:
        return "1"
    parts = []
    for p in sorted(vec):
        e = vec[p]
        parts.append(f"{p}^{e}" if e > 1 else f"{p}")
    return " * ".join(parts)


# =============================================================================
# MISSION 1: Orthogonal-Jump Geometry & Størmer Smooth-Slice Graphs G_B
# =============================================================================

def is_B_smooth(n: int, primes: Sequence[int]) -> bool:
    if n <= 0:
        return False
    for p in primes:
        while n % p == 0:
            n //= p
    return n == 1


def pell_fundamental(D: int) -> Tuple[int, int]:
    """Exact fundamental solution (x1, y1) of x^2 - D y^2 = 1 via continued fraction of sqrt(D)."""
    a0 = math.isqrt(D)
    assert a0 * a0 != D, f"D={D} is a perfect square"
    m, d, a = 0, 1, a0
    p_prev, p_curr = 1, a0
    q_prev, q_curr = 0, 1
    step = 0
    while True:
        m_next = d * a - m
        d_next = (D - m_next * m_next) // d
        a_next = (a0 + m_next) // d_next
        step += 1
        if d_next == 1:
            if step % 2 == 1:
                x1 = p_curr * p_curr + D * q_curr * q_curr
                y1 = 2 * p_curr * q_curr
            else:
                x1, y1 = p_curr, q_curr
            assert x1 * x1 - D * y1 * y1 == 1
            return x1, y1
        p_next = a_next * p_curr + p_prev
        q_next = a_next * q_curr + q_prev
        m, d, a = m_next, d_next, a_next
        p_prev, p_curr = p_curr, p_next
        q_prev, q_curr = q_curr, q_next


def solve_stormer_complete(B_primes: Sequence[int]) -> List[int]:
    """
    Compute the EXACT COMPLETE finite set of Størmer edges {n : n, n+1 both B-smooth}
    using Størmer's Pell reduction + Carmichael's (1913) primitive-prime-divisor bound k <= max(2, B+1).
    """
    B = max(B_primes)
    k_max = max(2, B + 1)
    Ds = [1]
    for p in B_primes:
        Ds = Ds + [x * p for x in Ds]
    Ds = Ds[1:]  # all 2^r - 1 squarefree B-smooth D > 1

    edges = set()
    for D in Ds:
        x1, y1 = pell_fundamental(D)
        if not is_B_smooth(y1, B_primes):
            continue
        xk, yk = x1, y1
        for _ in range(1, k_max + 1):
            if (xk & 1) == 1 and is_B_smooth(yk, B_primes):
                n = (xk - 1) >> 1
                if n >= 1 and is_B_smooth(n, B_primes) and is_B_smooth(n + 1, B_primes):
                    edges.add(n)
            xk, yk = xk * x1 + D * yk * y1, xk * y1 + yk * x1
    return sorted(edges)


def analyze_stormer_graph(edges: Sequence[int], next_prime: int) -> Dict[str, object]:
    """
    Analyze the active subgraph G_B^act induced by Størmer edges {(n, n+1)}.
    Since deg(v) <= 2, G_B^act decomposes into disjoint finite paths P_{m_1} u ... u P_{m_c}.
    Verifies numerical adjacency & Laplacian spectra against exact closed-form trigonometric formulas.
    """
    edge_set = set(edges)
    active_vertices = sorted(edge_set | {n + 1 for n in edge_set})
    v_to_idx = {v: i for i, v in enumerate(active_vertices)}
    nv = len(active_vertices)

    # Decompose into connected path components
    paths: List[List[int]] = []
    visited = set()
    for v in active_vertices:
        if v in visited:
            continue
        if (v - 1) in edge_set:
            continue  # not the start of a path
        comp = [v]
        cur = v
        while cur in edge_set:
            cur += 1
            comp.append(cur)
        for u in comp:
            visited.add(u)
        paths.append(comp)
    assert len(visited) == nv

    lengths = [len(p) for p in paths]
    max_len = max(lengths)
    assert max_len == next_prime - 1, f"Expected max chain {next_prime - 1}, got {max_len}"
    # Check all maximal paths
    max_paths = [p for p in paths if len(p) == max_len]
    assert paths[0] == list(range(1, next_prime)), "Initial chain must be {1, ..., p_{r+1}-1}"

    # Build explicit adjacency & Laplacian matrices and verify exact spectra
    A = np.zeros((nv, nv), dtype=np.float64)
    for n in edges:
        i, j = v_to_idx[n], v_to_idx[n + 1]
        A[i, j] = 1.0
        A[j, i] = 1.0
    D_mat = np.diag(A.sum(axis=1))
    L = D_mat - A

    adj_eigs_num = np.sort(linalg.eigvalsh(A))
    lap_eigs_num = np.sort(linalg.eigvalsh(L))

    adj_eigs_exact = np.sort(
        np.concatenate(
            [[2.0 * math.cos(math.pi * j / (m + 1)) for j in range(1, m + 1)] for m in lengths]
        )
    )
    lap_eigs_exact = np.sort(
        np.concatenate(
            [[4.0 * math.sin(math.pi * j / (2 * m)) ** 2 for j in range(m)] for m in lengths]
        )
    )

    adj_err = float(np.max(np.abs(adj_eigs_num - adj_eigs_exact)))
    lap_err = float(np.max(np.abs(lap_eigs_num - lap_eigs_exact)))
    assert adj_err < 1e-12, f"Adjacency spectrum mismatch: {adj_err}"
    assert lap_err < 1e-12, f"Laplacian spectrum mismatch: {lap_err}"

    rho_exact = 2.0 * math.cos(math.pi / next_prime)
    assert abs(float(adj_eigs_num[-1]) - rho_exact) < 1e-12
    assert len(paths) == nv - len(edges)  # forest Euler characteristic

    return {
        "n_edges": len(edges),
        "n_active_vertices": nv,
        "n_components": len(paths),
        "max_chain": max_len,
        "n_max_chains": len(max_paths),
        "max_n": max(edges),
        "length_dist": dict(sorted(Counter(lengths).items())),
        "rho_exact": rho_exact,
        "adj_err": adj_err,
        "lap_err": lap_err,
        "second_adj_eig": float(adj_eigs_num[-2]),
    }


def run_mission_1(data: Dict[str, np.ndarray]) -> Dict[int, List[int]]:
    print("=" * 84)
    print("MISSION 1: ORTHOGONAL-JUMP GEOMETRY & STØRMER SMOOTH-SLICE GRAPHS G_B")
    print("=" * 84)

    N = N_MAX
    primes = data["primes"]
    omega = data["omega"]
    Omega = data["Omega"]
    l2_sq = data["l2_sq"]
    rad = data["rad"]
    log_n = data["log_n"]
    log_rad = data["log_rad"]

    # 1A. Verify exact 90-degree orthogonality and metric identities across ALL 1 <= n <= N
    # Note: gcd(n, n+1) = 1 iff rad(n) and rad(n+1) are coprime; check directly on vectorized gcd!
    ns = np.arange(1, N + 1, dtype=np.int64)
    gcds = np.gcd(ns, ns + 1)
    assert np.all(gcds == 1), "Orthogonality failed!"

    # Verify d_rad metric axioms (positivity, symmetry, triangle inequality, translation invariance,
    # and exact equality with ln(p)-weighted Hamming distance) on exhaustive small set + random triples
    rng = np.random.default_rng(2026)
    test_vals = list(range(1, 26)) + [int(x) for x in rng.integers(1, 5000, size=40)]
    for a in test_vals[:15]:
        va = factorize_int(a)
        assert abs(d_rad_exact(a, a)) < 1e-15
        for b in test_vals[:15]:
            vb = factorize_int(b)
            dab = d_rad_exact(a, b)
            # Compare with weighted Hamming distance sum_{v_p(a) != v_p(b)} ln p
            hamming = sum(
                math.log(p) for p in (set(va) | set(vb)) if va.get(p, 0) != vb.get(p, 0)
            )
            assert abs(dab - hamming) < 1e-13
            assert abs(dab - d_rad_exact(b, a)) < 1e-13
            # Translation invariance in P: d_rad(c*a, c*b) == d_rad(a, b)
            c = 36  # 2^2 * 3^2
            assert abs(d_rad_exact(c * a, c * b) - dab) < 1e-13
            for d in test_vals[:10]:
                assert d_rad_exact(a, d) <= dab + d_rad_exact(b, d) + 1e-12

    # Exact constants from prime sums up to 10^6 (with analytical tail corrections where needed)
    p_float = primes.astype(np.float64)
    # Meissel-Mertens constant M (exact to 15 digits)
    M_MM = 0.26149721284764278
    # C_l2 = sum_p (3p - 1) / (p (p - 1)^2)
    C_l2_partial = float(np.sum((3.0 * p_float - 1.0) / (p_float * (p_float - 1.0) ** 2)))
    # Tail estimate: int_{N}^inf 3/(x^2 ln x) dx ~ 3/(N ln N) < 3e-7
    C_l2 = C_l2_partial + 3.0 / (N * math.log(N))
    # C_Omega = sum_p 1 / (p (p - 1))
    C_Omega = float(np.sum(1.0 / (p_float * (p_float - 1.0)))) + 1.0 / (N * math.log(N))
    # kappa_rad = sum_p ln(p) / (p (p - 1))
    kappa_rad = float(np.sum(np.log(p_float) / (p_float * (p_float - 1.0)))) + 1.0 / N
    # Mirsky consecutive-squarefree density prod_p (1 - 2/p^2)
    delta_sf2 = float(np.prod(1.0 - 2.0 / (p_float * p_float)))

    # Empirical means on 1 <= n <= N
    s_slice = slice(1, N + 1)
    s_next = slice(2, N + 2)

    d_log_jump = log_n[s_slice] + log_n[s_next]  # exact by orthogonality!
    drift_log = log_n[s_next] - log_n[s_slice]   # Lambda(Delta n) = ln(1 + 1/n)
    l2_jump_sq = l2_sq[s_slice] + l2_sq[s_next]  # exact Pythagoras by orthogonality!
    d_rad_jump = log_rad[s_slice] + log_rad[s_next]  # exact by orthogonality!
    rad_def_n = log_n[s_slice] - log_rad[s_slice]
    rad_def_jump = d_log_jump - d_rad_jump

    # Verify exactness of orthogonality-induced additive formulas on sample of 2000 integers
    spf = data["spf"]
    for n_test in range(1, 2001):
        vn = factorize_spf(n_test, spf)
        vn1 = factorize_spf(n_test + 1, spf)
        assert vec_inner(vn, vn1) == 0
        assert abs(d_rad_exact(n_test, n_test + 1) - d_rad_jump[n_test - 1]) < 1e-12
        assert sum((vn1.get(p, 0) - vn.get(p, 0)) ** 2 for p in set(vn) | set(vn1)) == int(
            l2_jump_sq[n_test - 1]
        )

    mean_omega = float(np.mean(omega[s_slice]))
    mean_Omega = float(np.mean(Omega[s_slice]))
    mean_l2_sq = float(np.mean(l2_sq[s_slice]))
    mean_l2_jump_sq = float(np.mean(l2_jump_sq))
    mean_d_log = float(np.mean(d_log_jump))
    mean_d_rad = float(np.mean(d_rad_jump))
    mean_rad_def = float(np.mean(rad_def_n))
    mean_rad_def_jump = float(np.mean(rad_def_jump))
    emp_sf2 = float(np.mean((rad[s_slice] == ns) & (rad[s_next] == ns + 1)))

    # Exact theoretical finite-N expectations via sum_{p <= N} floor(N/p)/N vs Mertens asymptotic
    llN = math.log(math.log(N))
    theo_omega_asym = llN + M_MM
    theo_Omega_asym = llN + M_MM + C_Omega
    theo_l2_sq_asym = llN + M_MM + C_l2
    theo_d_log = 2.0 * (math.log(N) - 1.0)
    theo_d_rad = 2.0 * (math.log(N) - 1.0 - kappa_rad)

    print(f"[1A] Exact Orthogonality & Jump-Length Laws across N = {N:,}:")
    print(f"  All {N:,} steps verified gcd(n, n+1) = 1 => <vec(n), S(vec(n))>_W = 0 (exact 90 deg).")
    print(f"  Metric axioms for d_rad (weighted Hamming sum_(v_p!=) ln p): VERIFIED.")
    print(f"  Exact constants:")
    print(f"    M (Meissel-Mertens)          = {M_MM:.10f}")
    print(f"    C_Omega = sum 1/(p(p-1))     = {C_Omega:.10f}")
    print(f"    C_l2    = sum (3p-1)/p(p-1)^2= {C_l2:.10f}")
    print(f"    kappa_rad = sum ln p/(p(p-1))= {kappa_rad:.10f}")
    print(f"    delta_sf2 = prod(1 - 2/p^2)  = {delta_sf2:.10f}")
    print(f"  Empirical vs Asymptotic Laws (N = {N:,}):")
    print(f"    E[omega(n)]          = {mean_omega:9.5f}  | ln ln N + M              = {theo_omega_asym:9.5f}")
    print(f"    E[Omega(n)]          = {mean_Omega:9.5f}  | ln ln N + M + C_Omega    = {theo_Omega_asym:9.5f}")
    print(f"    E[||n||_2^2]         = {mean_l2_sq:9.5f}  | ln ln N + M + C_l2       = {theo_l2_sq_asym:9.5f}")
    print(f"    E[||Delta n||_2^2]   = {mean_l2_jump_sq:9.5f}  | 2(ln ln N + M + C_l2)    = {2*theo_l2_sq_asym:9.5f}")
    print(f"    E[d_log(n, n+1)]     = {mean_d_log:9.5f}  | 2(ln N - 1)              = {theo_d_log:9.5f}")
    print(f"    E[d_rad(n, n+1)]     = {mean_d_rad:9.5f}  | 2(ln N - 1 - kappa_rad)  = {theo_d_rad:9.5f}")
    print(f"    E[ln(n/rad(n))]      = {mean_rad_def:9.5f}  | kappa_rad                = {kappa_rad:9.5f}")
    print(f"    E[Delta_def(n)]      = {mean_rad_def_jump:9.5f}  | 2 * kappa_rad            = {2*kappa_rad:9.5f}")
    print(f"    P(n(n+1) squarefree) = {emp_sf2:9.6f}  | prod(1 - 2/p^2)          = {delta_sf2:9.6f}")
    print(f"    Mean hyperplane drift E[ln(1+1/n)] = {float(np.mean(drift_log)):.6e} vs E[d_log] = {mean_d_log:.4f}")

    # Tight assertions against theoretical laws
    assert abs(mean_rad_def - kappa_rad) < 5e-3
    assert abs(mean_rad_def_jump - 2.0 * kappa_rad) < 1e-2
    assert abs(emp_sf2 - delta_sf2) < 1e-3
    assert abs(mean_l2_sq - theo_l2_sq_asym) < 5e-2
    assert abs(mean_l2_jump_sq - 2.0 * mean_l2_sq) < 1e-3

    # 1B. Størmer Smooth-Slice Graphs G_B for B in {3, 5, 7, 11, 13, 17, 19}
    print("\n[1B] Størmer Smooth-Slice Graphs G_B (Exact Complete Pell Enumeration vs Sieve <= 10^6):")
    B_list = [3, 5, 7, 11, 13, 17, 19]
    all_small_primes = [2, 3, 5, 7, 11, 13, 17, 19, 23]
    # Compute largest prime factor lpf[n] up to N+1 directly from spf
    lpf = np.ones(N + 2, dtype=np.int32)
    for p_np in primes:
        p = int(p_np)
        lpf[p::p] = p

    stormer_complete: Dict[int, List[int]] = {}
    header = (
        f"  {'B':>2} | {'r':>1} | {'|V_B<=1e6|':>10} | {'|E_B<=1e6|':>10} | {'|E_B(inf)|':>10} | "
        f"{'Comp':>4} | {'MaxCh':>5} | {'rho(G_B)=2cos(pi/q)':>19} | {'Max edge n':>10} | {'Complete<=1e6'}"
    )
    print(header)
    print("  " + "-" * (len(header) - 2))

    # Solve B=19 once (exact complete), then filter subsets AND also verify direct solve for B<=17
    edges_19_all = solve_stormer_complete([2, 3, 5, 7, 11, 13, 17, 19])
    for idx_b, B in enumerate(B_list):
        ps = [p for p in all_small_primes if p <= B]
        next_p = all_small_primes[len(ps)]
        # Direct exact Pell solve for each B (fast: < 5ms total)
        edges_exact = solve_stormer_complete(ps)
        assert edges_exact == [n for n in edges_19_all if is_B_smooth(n, ps) and is_B_smooth(n + 1, ps)]
        stormer_complete[B] = edges_exact

        # Cross-verify against brute-force sieve up to N = 10^6
        smooth_mask = lpf <= B
        v_count_1e6 = int(np.sum(smooth_mask[1 : N + 1]))
        sieve_edges = np.nonzero(smooth_mask[1 : N + 1] & smooth_mask[2 : N + 2])[0] + 1
        sieve_edges_list = [int(x) for x in sieve_edges]
        exact_le_1e6 = [n for n in edges_exact if n <= N]
        assert sieve_edges_list == exact_le_1e6, f"Sieve vs Pell mismatch at B={B}!"

        stats = analyze_stormer_graph(edges_exact, next_p)
        complete_flag = "YES (100%)" if stats["max_n"] <= N else f"NO ({len(edges_exact) - len(exact_le_1e6)} > 1e6)"
        print(
            f"  {B:2d} | {len(ps):1d} | {v_count_1e6:10,d} | {len(sieve_edges_list):10d} | "
            f"{stats['n_edges']:10d} | {stats['n_components']:4d} | {stats['max_chain']:5d} | "
            f"{stats['rho_exact']:19.12f} | {stats['max_n']:10,d} | {complete_flag}"
        )

    # Report the exact tail of G_19 above 10^6 and path-length distributions
    tail_19 = [n for n in stormer_complete[19] if n > N]
    print(f"  Exact B=19 Størmer edges with n > 10^6 ({len(tail_19)} pairs): {tail_19}")
    stats_19 = analyze_stormer_graph(stormer_complete[19], 23)
    print(f"  G_19^act path-length distribution {{vertices: count}}: {stats_19['length_dist']}")
    print(f"  Max spectral verification error across all B: adj < 1e-12, lap < 1e-12 (PASS).")

    # Verify known exact OEIS A002071 Størmer counts
    expected_counts = {3: 4, 5: 10, 7: 23, 11: 40, 13: 68, 17: 108, 19: 167}
    for B, cnt in expected_counts.items():
        assert len(stormer_complete[B]) == cnt, f"Count mismatch for B={B}"

    return stormer_complete


# =============================================================================
# MISSION 2: Exact Transfer Operator & Markov Spectrum of +1 (and +k)
# =============================================================================

def single_prime_binary_T(p: int, k: int) -> np.ndarray:
    """Exact 2x2 asymptotic Markov transition matrix T_p^(k) on X_p(n) = 1_{p|n}."""
    if k % p == 0:
        return np.eye(2, dtype=np.float64)
    return np.array(
        [[(p - 2.0) / (p - 1.0), 1.0 / (p - 1.0)], [1.0, 0.0]],
        dtype=np.float64,
    )


def ramanujan_sum_squarefree(d: int, k: int, primes_of_d: Sequence[int]) -> int:
    """Exact Ramanujan sum c_d(k) for squarefree d = prod_{p in primes_of_d} p."""
    val = 1
    for p in primes_of_d:
        val *= (p - 1) if (k % p == 0) else -1
    return val


def euler_phi_squarefree(primes_of_d: Sequence[int]) -> int:
    val = 1
    for p in primes_of_d:
        val *= p - 1
    return val


def build_tensor_binary_T(ps: Sequence[int], k: int) -> np.ndarray:
    T = np.array([[1.0]], dtype=np.float64)
    for p in ps:
        T = np.kron(T, single_prime_binary_T(p, k))
    return T


def build_empirical_binary_T(ps: Sequence[int], k: int, N: int) -> np.ndarray:
    """Live empirical 2^r x 2^r Markov transition matrix on n = 1..N for n -> n + k."""
    r = len(ps)
    n_states = 1 << r
    ns = np.arange(1, N + 1, dtype=np.int64)
    s_cur = np.zeros(N, dtype=np.int32)
    s_nxt = np.zeros(N, dtype=np.int32)
    for idx, p in enumerate(ps):
        bit = 1 << (r - 1 - idx)  # big-endian matches np.kron ordering!
        s_cur += ((ns % p) == 0).astype(np.int32) * bit
        s_nxt += (((ns + k) % p) == 0).astype(np.int32) * bit
    counts = np.bincount(s_cur * n_states + s_nxt, minlength=n_states * n_states).reshape(
        n_states, n_states
    )
    row_sums = counts.sum(axis=1, keepdims=True)
    return counts / row_sums


def build_exact_A_W(ps: Sequence[int], k: int) -> Tuple[np.ndarray, np.ndarray, np.ndarray]:
    """
    Exact r x r prime-divisibility conditional matrix A^(k)_{ij} = P(p_j | n+k | p_i | n),
    row-normalized Markov matrix W^(k), and closed-form Perron-Frobenius stationary vector pi^(k).
    """
    r = len(ps)
    q = np.array([1.0 / p for p in ps], dtype=np.float64)
    A = np.tile(q, (r, 1))
    for i, p in enumerate(ps):
        A[i, i] = 1.0 if (k % p == 0) else 0.0
    s = A.sum(axis=1)
    W = A / s[:, None]
    pi = (s * q) / np.sum(s * q)
    return A, W, pi


def solve_secular_A(ps: Sequence[int], k: int) -> np.ndarray:
    """
    Solve the exact secular equation for A^(k):
      f(lam) = sum_{p|k} (1/p)/(lam - (1 - 1/p)) + sum_{p!|k} (1/p)/(lam + 1/p) = 1
    strictly inside each interlacing pole interval.
    """
    poles = sorted([(1.0 - 1.0 / p) if (k % p == 0) else (-1.0 / p) for p in ps])
    # All poles are distinct because 1 - 1/p in [1/2, 1) and -1/p in [-1/2, 0) are strictly monotone in p
    assert len(set(round(x, 14) for x in poles)) == len(poles)

    def f(lam: float) -> float:
        total = 0.0
        for p in ps:
            pole = (1.0 - 1.0 / p) if (k % p == 0) else (-1.0 / p)
            total += (1.0 / p) / (lam - pole)
        return total - 1.0

    roots = []
    # r - 1 interior intervals (poles[i], poles[i+1])
    for i in range(len(poles) - 1):
        a, b = poles[i], poles[i + 1]
        eps = 1e-13 * max(1.0, abs(a), abs(b))
        # Expand inward from endpoints until sign change (f -> +inf at a+, -inf at b-)
        lo, hi = a + eps, b - eps
        while f(lo) <= 0:
            lo = a + 0.5 * (lo - a)
        while f(hi) >= 0:
            hi = b - 0.5 * (b - hi)
        roots.append(optimize.brentq(f, lo, hi, xtol=1e-15, rtol=1e-15))

    # Perron-Frobenius root to the right of poles[-1]
    lo = poles[-1] + 1e-12
    hi = poles[-1] + 2.0 + sum(1.0 / p for p in ps)
    while f(hi) >= 0:
        hi *= 2.0
    roots.append(optimize.brentq(f, lo, hi, xtol=1e-15, rtol=1e-15))
    return np.sort(np.array(roots, dtype=np.float64))


def solve_secular_W(ps: Sequence[int], k: int) -> np.ndarray:
    """
    Solve the exact secular equation for row-normalized Markov matrix W^(k):
      g(lam) = sum_i (1/(p_i s_i)) / (lam + d_i / s_i) = 1
    where d_i = 1/p_i - 1_{p_i | k}, s_i = H_r - 1/p_i + 1_{p_i | k}.
    """
    H = sum(1.0 / p for p in ps)
    terms = []
    for p in ps:
        ind = 1.0 if (k % p == 0) else 0.0
        s_i = H - 1.0 / p + ind
        d_i = 1.0 / p - ind
        pole = -d_i / s_i
        weight = 1.0 / (p * s_i)
        terms.append((pole, weight))
    terms.sort(key=lambda x: x[0])
    poles = [t[0] for t in terms]

    def g(lam: float) -> float:
        return sum(w / (lam - pole) for pole, w in terms) - 1.0

    roots = []
    for i in range(len(poles) - 1):
        a, b = poles[i], poles[i + 1]
        eps = 1e-13 * max(1.0, abs(a), abs(b))
        lo, hi = a + eps, b - eps
        while g(lo) <= 0:
            lo = a + 0.5 * (lo - a)
        while g(hi) >= 0:
            hi = b - 0.5 * (b - hi)
        roots.append(optimize.brentq(g, lo, hi, xtol=1e-15, rtol=1e-15))
    # Largest root is always exactly 1.0 (verify g(1.0) == 0!)
    assert abs(g(1.0)) < 1e-14
    roots.append(1.0)
    return np.sort(np.array(roots, dtype=np.float64))


def build_exact_valuation_K(p: int, k: int, M: int) -> np.ndarray:
    """
    Exact (M+1) x (M+1) truncated valuation transfer operator K_{p, M}^(k)
    for v_p(n) -> v_p(n+k) on states {0, 1, ..., M-1, >=M}.
    By Theorem 2D: K_p^(k) = I_m oplus K_p^(1) where m = v_p(k).
    """
    m = 0
    tmp = k
    while tmp % p == 0:
        tmp //= p
        m += 1
    assert M > m, "Require truncation level M > v_p(k) to capture the active tail."
    K = np.zeros((M + 1, M + 1), dtype=np.float64)
    # States 0 .. m-1 are frozen
    for a in range(m):
        K[a, a] = 1.0
    # State m transitions into m, m+1, ..., M-1, >=M
    K[m, m] = (p - 2.0) / (p - 1.0)
    for b in range(m + 1, M):
        K[m, b] = 1.0 / (p ** (b - m))
    K[m, M] = 1.0 / ((p - 1.0) * (p ** (M - m - 1)))
    # States a > m deterministically jump to m
    for a in range(m + 1, M + 1):
        K[a, m] = 1.0
    return K


def build_empirical_valuation_K(p: int, k: int, M: int, N: int) -> np.ndarray:
    """Live empirical (M+1) x (M+1) transition matrix of min(v_p(n), M) -> min(v_p(n+k), M)."""
    ns = np.arange(1, N + 1, dtype=np.int64)
    v_cur = np.zeros(N, dtype=np.int32)
    v_nxt = np.zeros(N, dtype=np.int32)
    pk = p
    for _ in range(M):
        v_cur += ((ns % pk) == 0).astype(np.int32)
        v_nxt += (((ns + k) % pk) == 0).astype(np.int32)
        pk *= p
    size = M + 1
    counts = np.bincount(v_cur * size + v_nxt, minlength=size * size).reshape(size, size)
    return counts / counts.sum(axis=1, keepdims=True)


def run_mission_2() -> None:
    print("\n" + "=" * 84)
    print("MISSION 2: EXACT TRANSFER OPERATOR & MARKOV SPECTRUM OF +1 (AND +k)")
    print("=" * 84)
    N = N_MAX

    # --- Level 1: Full 2^r x 2^r Binary-Support Markov Operator T_r^(k) ---
    ps5 = [2, 3, 5, 7, 11]
    r5 = len(ps5)
    # Product stationary measure pi_r
    pi5 = np.array([1.0], dtype=np.float64)
    for p in ps5:
        pi5 = np.kron(pi5, np.array([1.0 - 1.0 / p, 1.0 / p]))

    print(f"[2A] Full 2^r-State Binary-Support Operator T_r^(k) on P_5 = {ps5} (32x32, N={N:,}):")
    print("     Exact Theorem: Spec(T_r^(k)) = { c_d(k) / phi(d) : d | prod_{i<=r} p_i }.")
    for k in [1, 2, 3, 6, 30]:
        T_exact = build_tensor_binary_T(ps5, k)
        # Verify row-stochasticity and exact detailed balance
        assert np.max(np.abs(T_exact.sum(axis=1) - 1.0)) < 1e-14
        db_err = float(np.max(np.abs(pi5[:, None] * T_exact - (pi5[:, None] * T_exact).T)))
        assert db_err < 1e-14

        # Exact Ramanujan-sum eigenvalues + exact orthogonal eigenbasis verification
        eigs_theo = []
        eigvecs_cols = []
        norms_sq = []
        for mask in range(1 << r5):
            sub_ps = [ps5[i] for i in range(r5) if (mask >> (r5 - 1 - i)) & 1]
            d = 1
            for p in sub_ps:
                d *= p
            lam = ramanujan_sum_squarefree(d, k, sub_ps) / euler_phi_squarefree(sub_ps)
            eigs_theo.append(lam)
            # Construct exact eigenvector psi_d(sigma) = prod_{p | d} (1 - p * sigma_p)
            psi = np.array([1.0], dtype=np.float64)
            for i, p in enumerate(ps5):
                if (mask >> (r5 - 1 - i)) & 1:
                    psi = np.kron(psi, np.array([1.0, 1.0 - p]))
                else:
                    psi = np.kron(psi, np.array([1.0, 1.0]))
            # Verify T_exact @ psi = lam * psi
            assert float(np.max(np.abs(T_exact @ psi - lam * psi))) < 1e-13
            # Verify L^2(pi_r) norm^2 == phi(d)
            norm2 = float(np.sum(pi5 * psi * psi))
            assert abs(norm2 - euler_phi_squarefree(sub_ps)) < 1e-12
            eigvecs_cols.append(psi)
            norms_sq.append(norm2)

        # Verify orthogonality of eigenbasis in L^2(pi_r)
        V = np.column_stack(eigvecs_cols)
        gram = V.T @ (pi5[:, None] * V)
        assert float(np.max(np.abs(gram - np.diag(norms_sq)))) < 1e-12

        # Compare theoretical eigenvalues with numerical eigvals of T_exact AND live empirical T_emp
        eigs_theo_sorted = np.sort(np.array(eigs_theo))
        eigs_num_exact = np.sort(np.real(linalg.eigvals(T_exact)))
        assert float(np.max(np.abs(eigs_theo_sorted - eigs_num_exact))) < 1e-13

        T_emp = build_empirical_binary_T(ps5, k, N)
        eigs_emp = np.sort(np.real(linalg.eigvals(T_emp)))
        mat_err = float(np.max(np.abs(T_emp - T_exact)))
        eig_err = float(np.max(np.abs(eigs_emp - eigs_theo_sorted)))
        assert mat_err < 2e-3 and eig_err < 2e-3

        mult_1 = int(np.sum(np.abs(eigs_theo_sorted - 1.0) < 1e-12))
        omega_r_k = sum(1 for p in ps5 if k % p == 0)
        assert mult_1 == (1 << omega_r_k)
        non_frozen = [p for p in ps5 if k % p != 0]
        p_min = min(non_frozen) if non_frozen else None
        # Compute both absolute gap (1 - max_{lam != 1} |lam|) and nontrivial gap (1 - max_{|lam| < 1} |lam|)
        non_unit = [abs(x) for x in eigs_theo_sorted if abs(x - 1.0) > 1e-12]
        nontriv = [abs(x) for x in eigs_theo_sorted if abs(abs(x) - 1.0) > 1e-12]
        abs_gap = 1.0 - max(non_unit) if non_unit else 0.0
        aper_gap = 1.0 - max(nontriv) if nontriv else 0.0
        print(
            f"  k={k:2d}: mult(1)={mult_1:2d}=2^{omega_r_k}, p_min={str(p_min):>4}, "
            f"abs_gap={abs_gap:.4f}, nontriv_gap={aper_gap:.4f} | emp_mat_err={mat_err:.2e}, emp_eig_err={eig_err:.2e}"
        )

    # Non-Markovian Poincare recurrence contrast: (T_r^(1))^t vs true t-step T_r^(t)
    T1 = build_tensor_binary_T(ps5, 1)
    print("\n  Non-Markovian Poincare Recurrence Contrast (P_5, Markov (T^(1))^t vs True T^(t)):")
    for t in [1, 2, 3, 5, 6]:
        T_markov_t = np.linalg.matrix_power(T1, t)
        T_true_t = build_tensor_binary_T(ps5, t)
        T_emp_t = build_empirical_binary_T(ps5, t, N)
        # Track the d=2 and d=3 modes
        err_true = float(np.max(np.abs(T_emp_t - T_true_t)))
        err_markov = float(np.max(np.abs(T_emp_t - T_markov_t)))
        l3_markov = (-0.5) ** t
        l3_true = 1.0 if (t % 3 == 0) else -0.5
        print(
            f"    t={t}: lam_3 Markov=(-1/2)^t={l3_markov:+.4f} vs True c_3(t)/2={l3_true:+.4f} "
            f"| ||T_emp - T_true||={err_true:.2e}, ||T_emp - (T_1)^t||={err_markov:.2e}"
        )
        assert err_true < 2e-3
        if t >= 2:
            assert err_markov > 0.2  # True flow strongly diverges from Markov power!

    # --- Level 2 & Level 3: r x r Prime-Divisibility A^(k) and Row-Normalized Markov W^(k) ---
    ps10 = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29]
    r10 = len(ps10)
    ns = np.arange(1, N + 1, dtype=np.int64)
    # Indicator matrix I_cur[i, n-1] = 1_{p_i | n}
    I_cur = np.vstack([(ns % p == 0).astype(np.float64) for p in ps10])
    counts_i = I_cur.sum(axis=1)

    print(f"\n[2B] r x r Prime-Divisibility Operators A^(k) & Row-Normalized W^(k) (r={r10}, P_10<=29, N={N:,}):")
    for k in [1, 2, 3, 6, 30]:
        A_exact, W_exact, pi_exact = build_exact_A_W(ps10, k)
        # Verify exact secular equations match numerical eigenvalues to < 1e-12
        eigs_A_sec = solve_secular_A(ps10, k)
        eigs_A_num = np.sort(np.real(linalg.eigvals(A_exact)))
        assert float(np.max(np.abs(eigs_A_sec - eigs_A_num))) < 1e-12

        # Verify exact right eigenvectors of A^(k): v_i(mu) = 1 / (mu + d_i^(k))
        d_vec = np.array([(1.0 / p) - (1.0 if k % p == 0 else 0.0) for p in ps10])
        for mu in eigs_A_sec:
            v = 1.0 / (mu + d_vec)
            res = float(np.max(np.abs(A_exact @ v - mu * v)) / np.max(np.abs(v)))
            assert res < 1e-11

        eigs_W_sec = solve_secular_W(ps10, k)
        eigs_W_num = np.sort(np.real(linalg.eigvals(W_exact)))
        assert float(np.max(np.abs(eigs_W_sec - eigs_W_num))) < 1e-12

        # Verify exact Perron-Frobenius stationary distribution & detailed balance for W^(k)
        assert float(np.max(np.abs(pi_exact @ W_exact - pi_exact))) < 1e-14
        db_W = float(np.max(np.abs(pi_exact[:, None] * W_exact - (pi_exact[:, None] * W_exact).T)))
        assert db_W < 1e-14

        # Build live empirical A_emp and W_emp on n = 1..N
        I_nxt = np.vstack([((ns + k) % p == 0).astype(np.float64) for p in ps10])
        A_emp = (I_cur @ I_nxt.T) / counts_i[:, None]
        W_emp = A_emp / A_emp.sum(axis=1, keepdims=True)

        err_A = float(np.max(np.abs(A_emp - A_exact)))
        err_W = float(np.max(np.abs(W_emp - W_exact)))
        eigs_A_emp = np.sort(np.real(linalg.eigvals(A_emp)))
        eigs_W_emp = np.sort(np.real(linalg.eigvals(W_emp)))
        eig_err_A = float(np.max(np.abs(eigs_A_emp - eigs_A_sec)))
        eig_err_W = float(np.max(np.abs(eigs_W_emp - eigs_W_sec)))
        assert err_A < 5e-4 and err_W < 5e-4
        assert eig_err_A < 5e-4 and eig_err_W < 5e-4

        # Check diagonal flip 0 -> 1 for p | k
        diag_str = "".join("1" if A_emp[i, i] > 0.5 else "0" for i in range(r10))
        expected_diag = "".join("1" if k % p == 0 else "0" for p in ps10)
        assert diag_str == expected_diag

        # Spectral gap of W^(k): 1 - max_{lambda != 1} |lambda|
        lam2_mod = float(np.max(np.abs(eigs_W_sec[:-1])))
        print(
            f"  k={k:2d} diag={diag_str}: A_PF={eigs_A_sec[-1]:.6f} (emp_err={eig_err_A:.2e}) | "
            f"W gap=1-{lam2_mod:.5f}={1-lam2_mod:.5f} (emp_mat={err_W:.2e}, emp_eig={eig_err_W:.2e})"
        )

    # Verify asymptotic formula for W^(1)'s most-negative eigenvalue lambda_r as r grows
    print("\n  Asymptotic Mixing Rate of W^(1) as r -> inf: lam_r = -1/(2H_r - 1) + 1/(4H_r^2) + O(H_r^-3):")
    # Sieve first 200 primes
    small_sieve = np.ones(1300, dtype=bool)
    small_sieve[:2] = False
    for i in range(2, 37):
        if small_sieve[i]:
            small_sieve[i * i :: i] = False
    first_primes = [int(p) for p in np.nonzero(small_sieve)[0]]
    for r_test in [5, 10, 25, 50, 100, 200]:
        ps_r = first_primes[:r_test]
        H_r = sum(1.0 / p for p in ps_r)
        lam_r = float(solve_secular_W(ps_r, 1)[0])
        pole_1 = -1.0 / (2.0 * H_r - 1.0)
        pole_2 = -1.0 / (3.0 * H_r - 1.0)
        assert pole_1 < lam_r < pole_2  # exact interlacing bound!
        asym_2 = pole_1 + 1.0 / (4.0 * H_r * H_r)
        print(
            f"    r={r_test:3d} (p_r={ps_r[-1]:4d}, H_r={H_r:.4f}): "
            f"lam_r={lam_r:+.7f}, pole_1={pole_1:+.7f}, 2nd-order={asym_2:+.7f}, gap={1+lam_r:.6f}"
        )

    # --- Level 4: Exact Full Prime-Valuation Transfer Operator K_p^(k) = I_{v_p(k)} oplus K_p^(1) ---
    print(f"\n[2C] Exact Full Valuation Transfer Operator K_p^(k) = I_{{v_p(k)}} oplus K_p^(1) (M=5, N={N:,}):")
    M_trunc = 5
    for p, k in [(2, 1), (2, 2), (2, 4), (3, 1), (3, 3), (3, 9), (5, 1), (5, 5)]:
        m = 0
        tmp = k
        while tmp % p == 0:
            tmp //= p
            m += 1
        K_exact = build_exact_valuation_K(p, k, M_trunc)
        # Exact stationary geometric measure truncated at >= M
        nu = np.array([(p - 1.0) / (p ** (b + 1)) for b in range(M_trunc)] + [1.0 / (p**M_trunc)])
        assert abs(float(np.sum(nu)) - 1.0) < 1e-15
        assert float(np.max(np.abs(nu @ K_exact - nu))) < 1e-14
        db_K = float(np.max(np.abs(nu[:, None] * K_exact - (nu[:, None] * K_exact).T)))
        assert db_K < 1e-14

        # Exact theoretical spectrum: {1 (mult m+1), -1/(p-1) (mult 1), 0 (mult M - m - 1)}
        spec_theo = np.sort(
            np.array([1.0] * (m + 1) + [-1.0 / (p - 1.0)] + [0.0] * (M_trunc - m - 1))
        )
        spec_num = np.sort(np.real(linalg.eigvals(K_exact)))
        assert float(np.max(np.abs(spec_num - spec_theo))) < 1e-13

        K_emp = build_empirical_valuation_K(p, k, M_trunc, N)
        spec_emp = np.sort(np.real(linalg.eigvals(K_emp)))
        mat_err = float(np.max(np.abs(K_emp - K_exact)))
        eig_err = float(np.max(np.abs(spec_emp - spec_theo)))
        assert mat_err < 3e-3 and eig_err < 3e-3
        print(
            f"  (p={p}, k={k}, v_p(k)={m}): exact Spec = {{1^{m+1}, {-1/(p-1):+.4f}, 0^{M_trunc-m-1}}} | "
            f"emp_mat_err={mat_err:.2e}, emp_eig_err={eig_err:.2e}"
        )

    # Verify cross-prime valuation independence: P(v_q(n+k)=b | v_p(n)=a) == (q-1)/q^(b+1)
    for p, q in [(2, 3), (3, 5)]:
        M_c = 4
        vp = np.zeros(N, dtype=np.int32)
        vq_nxt = np.zeros(N, dtype=np.int32)
        pk, qk = p, q
        for _ in range(M_c):
            vp += ((ns % pk) == 0).astype(np.int32)
            vq_nxt += (((ns + 1) % qk) == 0).astype(np.int32)
            pk *= p
            qk *= q
        sz = M_c + 1
        cnt = np.bincount(vp * sz + vq_nxt, minlength=sz * sz).reshape(sz, sz)
        P_cross_emp = cnt / cnt.sum(axis=1, keepdims=True)
        nu_q = np.array([(q - 1.0) / (q ** (b + 1)) for b in range(M_c)] + [1.0 / (q**M_c)])
        P_cross_theo = np.tile(nu_q, (sz, 1))
        err_cross = float(np.max(np.abs(P_cross_emp - P_cross_theo)))
        assert err_cross < 5e-3
        print(f"  Cross-prime independence (p={p} -> q={q}, k=1): max_err vs Geom(1-1/q) = {err_cross:.2e} (PASS)")

    # Verify joint 2-prime valuation tensor product K_{2,3}^(k) with divisor-count multiplicities
    for k in [1, 6, 12]:
        K2 = build_exact_valuation_K(2, k, 4)
        K3 = build_exact_valuation_K(3, k, 4)
        K23 = np.kron(K2, K3)
        eigs_23 = np.sort(np.real(linalg.eigvals(K23)))
        v2 = (k & -k).bit_length() - 1
        v3 = 0
        t = k
        while t % 3 == 0:
            t //= 3
            v3 += 1
        # Exact nonzero eigenvalues: d in {1, 2, 3, 6} with multiplicities prod_{p!|d} (v_p(k)+1)
        nz_theo = (
            [1.0] * ((v2 + 1) * (v3 + 1))
            + [-1.0] * (v3 + 1)
            + [-0.5] * (v2 + 1)
            + [0.5] * 1
        )
        nz_theo_full = np.sort(np.array(nz_theo + [0.0] * (25 - len(nz_theo))))
        assert float(np.max(np.abs(eigs_23 - nz_theo_full))) < 1e-12
    # Verify spectral degeneracy example: d1 = 13 and d2 = 2*3*7 = 42 both give mu(d)/phi(d) = -1/12
    assert ramanujan_sum_squarefree(13, 1, [13]) / euler_phi_squarefree([13]) == -1.0 / 12.0
    assert ramanujan_sum_squarefree(42, 1, [2, 3, 7]) / euler_phi_squarefree([2, 3, 7]) == -1.0 / 12.0
    print("  Joint valuation tensor multiplicities tau(k_r / gcd(k_r, d^inf)) & degeneracy (13 vs 42 -> -1/12): PASS.")


# =============================================================================
# MISSION 3: Deformed Prime-Space Addition (Tropical beta=inf to Arithmetic beta=1)
# =============================================================================

def maslov_real(a: float, b: float, beta: float) -> float:
    if math.isinf(beta):
        return max(a, b)
    m = max(a, b)
    r = min(a, b) / m
    return m * ((1.0 + r**beta) ** (1.0 / beta))


def proj_log_nearest(x: float) -> int:
    """Nearest lattice point in P under the log-l1 metric |ln n - ln x| (geometric midpoint sqrt(k(k+1)))."""
    k = int(math.floor(x))
    if k < 1:
        return 1
    if x * x < k * (k + 1):
        return k
    return k + 1


def proj_linear_round(x: float) -> int:
    return max(1, int(math.floor(x + 0.5)))


def oplus_proj(a: int, b: int, beta: float, proj=proj_log_nearest) -> int:
    if math.isinf(beta):
        return max(a, b)
    if beta == 1.0:
        return a + b
    return proj(maslov_real(float(a), float(b), beta))


def oplus_fact(a: int, b: int, beta: float, proj=proj_log_nearest) -> int:
    """Factored projection preserving exact Tropical-Orthogonal Factorization & Distributivity."""
    g = math.gcd(a, b)
    u, v = a // g, b // g
    return g * oplus_proj(u, v, beta, proj=proj)


def mellin_kernel_K(beta: float, s: complex, z: complex) -> complex:
    if math.isinf(beta):
        return s / (z * (s - z))
    return (
        special.gamma(z / beta)
        * special.gamma((s - z) / beta)
        / (beta * special.gamma(s / beta))
    )


def run_mission_3() -> None:
    print("\n" + "=" * 84)
    print("MISSION 3: DEFORMED PRIME-SPACE ADDITION (TROPICAL beta=inf TO ARITHMETIC beta=1)")
    print("=" * 84)

    # 3A. Exact Tropical-Orthogonal Factorization across ALL 1 <= a, b <= 200 (40,000 pairs)
    vecs = {n: factorize_int(n) for n in range(1, 405)}
    for a in range(1, 201):
        va = vecs[a]
        for b in range(1, 201):
            vb = vecs[b]
            g = math.gcd(a, b)
            vg = vec_min(va, vb)
            assert vec_to_int(vg) == g
            vu = vec_sub(va, vg)
            vv = vec_sub(vb, vg)
            assert vec_inner(vu, vv) == 0
            u, v = a // g, b // g
            vJ = vecs[u + v]
            # Strict mutual orthogonality of the triple (u, v, J(u, v))
            assert vec_inner(vu, vJ) == 0 and vec_inner(vv, vJ) == 0
            # Exact tropical-orthogonal factorization identity
            assert vec_add(vg, vJ) == vecs[a + b]
            # Unification check with lcm: lcm(a,b) = min(a,b) + (u + v)
            assert vec_add(vg, vec_add(vu, vv)) == vec_max(va, vb)

    print("[3A] Exact Tropical-Orthogonal Factorization verified exhaustively on 40,000 pairs (a,b <= 200):")
    print("     vec(a+b) = min(vec(a),vec(b)) + J(u,v), with <u,v> = <u,J> = <v,J> = 0 (100% PASS).")

    # 3B. Rigorous Semiring Axiom Audit for Maslov, Unfactored Projection, and Factored Projection
    betas_test = [1.0, 1.25, 1.5, 2.0, 3.0, 5.0, 10.0, float("inf")]
    print("\n[3B] Semiring Axiom Audit Across beta in [1, inf]:")

    # (i) Scalar Maslov on R_{>0}: Commutativity, Associativity, Distributivity hold for ALL beta;
    #     Integrality breaks for ALL beta in (1, inf) (already at 1 boxplus_beta 1 = 2^(1/beta) in (1,2)).
    for beta in betas_test:
        for a, b, c in [(2.0, 3.0, 5.0), (1.0, 7.0, 11.0), (6.0, 10.0, 15.0)]:
            assert abs(maslov_real(a, b, beta) - maslov_real(b, a, beta)) < 1e-13
            lhs = maslov_real(maslov_real(a, b, beta), c, beta)
            rhs = maslov_real(a, maslov_real(b, c, beta), beta)
            assert abs(lhs - rhs) < 1e-12
            assert abs(maslov_real(c * a, c * b, beta) - c * maslov_real(a, b, beta)) < 1e-12
        if 1.0 < beta < float("inf"):
            val11 = maslov_real(1.0, 1.0, beta)
            assert 1.0 < val11 < 2.0  # Theorem 3A: integrality fails at (1,1)!

    # Pythagorean locus at beta=2 vs FLT emptiness at beta=3, 4, 5 on a, b <= 100
    pyth_hits = 0
    for a in range(1, 101):
        for b in range(a, 101):
            c2 = a * a + b * b
            r2 = math.isqrt(c2)
            if r2 * r2 == c2:
                pyth_hits += 1
            for n_exp in (3, 4, 5):
                cn = a**n_exp + b**n_exp
                rn = round(cn ** (1.0 / n_exp))
                assert rn**n_exp != cn, "FLT counterexample?!"
    assert pyth_hits > 0
    print(f"  Maslov boxplus_beta on R_>0: Comm/Assoc/Distrib HOLD for all beta; Integrality ONLY at {{1, inf}}.")
    print(f"    (At beta=2: {pyth_hits} Pythagorean hits for 1<=a<=b<=100; at beta=3,4,5: 0 hits by FLT.)")

    # (ii) Unfactored projection oplus_proj & (iii) Factored projection oplus_fact
    print("\n  Nearest-lattice projections (log-metric) — Axiom Rates on {1..25}^3 & Constructive Proofs:")
    print(
        f"  {'beta':>5} | {'proj Dist%':>10} | {'proj Assoc%':>11} | {'fact Dist%':>10} | "
        f"{'fact Assoc%':>11} | {'fact Orth%':>10} | {'Constructive witness'}"
    )
    print("  " + "-" * 96)

    grid_n = 25
    for beta in betas_test:
        # Measure exact violation rates on {1..25}^3
        p_dist_v = p_assoc_v = f_dist_v = f_assoc_v = f_orth_v = 0
        total_triples = grid_n**3
        total_coprime = 0
        for a in range(1, grid_n + 1):
            for b in range(1, grid_n + 1):
                p_ab = oplus_proj(a, b, beta)
                f_ab = oplus_fact(a, b, beta)
                assert p_ab == oplus_proj(b, a, beta)
                assert f_ab == oplus_fact(b, a, beta)
                if math.gcd(a, b) == 1:
                    total_coprime += 1
                    if math.gcd(f_ab, a * b) != 1:
                        f_orth_v += 1
                for c in range(1, grid_n + 1):
                    # Distributivity: (c*a) oplus (c*b) == c * (a oplus b)
                    if oplus_proj(c * a, c * b, beta) != c * p_ab:
                        p_dist_v += 1
                    if oplus_fact(c * a, c * b, beta) != c * f_ab:
                        f_dist_v += 1
                    # Associativity: (a oplus b) oplus c == a oplus (b oplus c)
                    if oplus_proj(p_ab, c, beta) != oplus_proj(a, oplus_proj(b, c, beta), beta):
                        p_assoc_v += 1
                    if oplus_fact(f_ab, c, beta) != oplus_fact(a, oplus_fact(b, c, beta), beta):
                        f_assoc_v += 1

        # Exact assertion: factored projection ALWAYS satisfies exact distributivity!
        assert f_dist_v == 0, f"Factored distributivity failed at beta={beta}!"
        if beta == 1.0 or math.isinf(beta):
            assert p_dist_v == 0 and p_assoc_v == 0 and f_assoc_v == 0
            if beta == 1.0:
                assert f_orth_v == 0
            witness_str = "EXACT SEMIRING"
        else:
            # Constructive proof of distributivity failure for oplus_proj at ANY beta in (1, inf)
            alpha = 2.0 ** (1.0 / beta)
            c_dist = int(math.ceil(2.0 / min(alpha - 1.0, 2.0 - alpha))) + 1
            assert oplus_proj(c_dist, c_dist, beta) != c_dist * oplus_proj(1, 1, beta)

            # Constructive proof of associativity failure for BOTH oplus_proj and oplus_fact
            # Pick a prime n_f first so that b_f = floor((0.375 * beta * n_f^(beta-1))^(1/beta)) >= 30
            # and a_f = b_f - 1, ab_f < n_f; primality of n_f guarantees gcd(n_f, .) = 1 automatically!
            def _is_prime_small(x: int) -> bool:
                if x < 2:
                    return False
                if x % 2 == 0:
                    return x == 2
                d = 3
                while d * d <= x:
                    if x % d == 0:
                        return False
                    d += 2
                return True

            n_lb = max(
                500,
                int(math.ceil(50.0 * beta)),
                int(math.ceil(((30.0**beta) / (0.375 * beta)) ** (1.0 / (beta - 1.0)))),
            )
            n_f = n_lb if (n_lb % 2 == 1) else (n_lb + 1)
            while not _is_prime_small(n_f):
                n_f += 2

            b_f = int(math.floor((0.375 * beta * (n_f ** (beta - 1.0))) ** (1.0 / beta)))
            a_f = b_f - 1
            assert a_f >= 20 and b_f < n_f

            # Witness for unfactored oplus_proj: (b_f, b_f, n_f)
            lhs_p = oplus_proj(oplus_proj(b_f, b_f, beta), n_f, beta)
            rhs_p = oplus_proj(b_f, oplus_proj(b_f, n_f, beta), beta)
            assert rhs_p == n_f and lhs_p > rhs_p

            # Witness for factored oplus_fact: coprime (a_f, b_f, n_f)
            ab_f = oplus_fact(a_f, b_f, beta)
            assert ab_f < n_f and math.gcd(n_f, a_f) == 1 and math.gcd(n_f, b_f) == 1 and math.gcd(n_f, ab_f) == 1
            lhs_f = oplus_fact(ab_f, n_f, beta)
            rhs_f = oplus_fact(a_f, oplus_fact(b_f, n_f, beta), beta)
            assert rhs_f == n_f and lhs_f > rhs_f

            # Check idempotence threshold beta = 2 for log-nearest projection
            if beta > 2.0:
                for x in range(1, 31):
                    assert oplus_fact(x, x, beta) == x  # EXACT idempotence for beta > 2!
            witness_str = f"fact({a_f},{b_f},{n_f}): {lhs_f}!={rhs_f}"

        print(
            f"  {beta:5.2f} | {100*p_dist_v/total_triples:9.2f}% | "
            f"{100*p_assoc_v/total_triples:10.2f}% | {100*f_dist_v/total_triples:9.2f}% | "
            f"{100*f_assoc_v/total_triples:10.2f}% | {100*f_orth_v/total_coprime:9.2f}% | {witness_str}"
        )

    # 3C. Dirichlet-Series / Mellin-Barnes Convolution Verification
    print("\n[3C] Dirichlet-Series / Mellin-Barnes Deformation (a^beta + b^beta)^(-s/beta):")
    s_val = 4.0
    c_line = 2.0
    for beta in [1.0, 1.5, 2.0, 3.0, 5.0, 10.0]:
        for a, b in [(2, 3), (3, 5)]:
            exact_lhs = (a**beta + b**beta) ** (-s_val / beta)

            def integrand_re(t: float) -> float:
                z = complex(c_line, t)
                val = mellin_kernel_K(beta, s_val, z) * (a ** (-z)) * (b ** (-(s_val - z)))
                return float(np.real(val)) / (2.0 * math.pi)

            approx_rhs, _ = integrate.quad(integrand_re, -40.0, 40.0, limit=200, epsabs=1e-11, epsrel=1e-11)
            assert abs(exact_lhs - approx_rhs) < 1e-8, f"Mellin failed at beta={beta}: {exact_lhs} vs {approx_rhs}"
    print("  Mellin-Barnes identity (a^beta+b^beta)^(-s/beta) = (1/2pi i) int K_beta(s,z) a^-z b^-(s-z) dz: < 1e-8 (PASS).")

    # Verify exact Dirichlet series special values at s = 4:
    #   beta=1:   zeta(s-1) - zeta(s)
    #   beta=2:   zeta(s/2) * L(s/2, chi_{-4}) - zeta(s)  (Epstein zeta)
    #   beta=inf: 2*zeta(s-1) - zeta(s)
    #   lcm:      zeta(s)^3 / zeta(2s)
    s_dir = 4.0
    M_sum = 350
    grid = np.arange(1, M_sum + 1, dtype=np.float64)
    A_g, B_g = np.meshgrid(grid, grid, indexing="ij")

    zeta_3 = float(special.zeta(3.0))
    zeta_4 = math.pi**4 / 90.0
    zeta_2 = math.pi**2 / 6.0
    zeta_8 = math.pi**8 / 9450.0
    # Catalan's constant G = L(2, chi_{-4}) = sum_{k>=0} (-1)^k / (2k+1)^2
    catalan_G = float(sum(((-1.0) ** k) / ((2 * k + 1) ** 2) for k in range(50000)))
    # Check accuracy: 0.915965594177219
    assert abs(catalan_G - 0.915965594177219) < 1e-8

    val_b1_num = float(np.sum((A_g + B_g) ** (-s_dir)))
    val_b1_exact = zeta_3 - zeta_4
    val_b2_num = float(np.sum((A_g**2 + B_g**2) ** (-s_dir / 2.0)))
    val_b2_exact = zeta_2 * catalan_G - zeta_4
    val_binf_num = float(np.sum(np.maximum(A_g, B_g) ** (-s_dir)))
    val_binf_exact = 2.0 * zeta_3 - zeta_4

    # Exact lcm Dirichlet series sum_{a,b <= M} lcm(a,b)^(-4) vs zeta(4)^3 / zeta(8)
    A_i, B_i = np.meshgrid(np.arange(1, M_sum + 1, dtype=np.int64), np.arange(1, M_sum + 1, dtype=np.int64))
    lcm_grid = (A_i // np.gcd(A_i, B_i)) * B_i
    val_lcm_num = float(np.sum(lcm_grid.astype(np.float64) ** (-s_dir)))
    val_lcm_exact = (zeta_4**3) / zeta_8

    print(f"  Dirichlet-series evaluations at s = {s_dir:.0f} (M={M_sum} truncation vs exact analytic):")
    print(f"    (zeta +_1   zeta)(4) = {val_b1_num:.8f}  | zeta(3) - zeta(4)           = {val_b1_exact:.8f}")
    print(f"    (zeta +_2   zeta)(4) = {val_b2_num:.8f}  | zeta(2)*G - zeta(4)         = {val_b2_exact:.8f}")
    print(f"    (zeta +_inf zeta)(4) = {val_binf_num:.8f}  | 2*zeta(3) - zeta(4)         = {val_binf_exact:.8f}")
    print(f"    (zeta +_lcm zeta)(4) = {val_lcm_num:.8f}  | zeta(4)^3 / zeta(8)         = {val_lcm_exact:.8f}")
    assert abs(val_b1_num - val_b1_exact) < 5e-5
    assert abs(val_b2_num - val_b2_exact) < 5e-5
    assert abs(val_binf_num - val_binf_exact) < 5e-5
    assert abs(val_lcm_num - val_lcm_exact) < 5e-5

    # Verify exact residue formula Res_{s=2} (zeta +_beta zeta)(s) = K_beta(2, 1) = Gamma(1/beta)^2 / (beta * Gamma(2/beta))
    # via lattice-point counting 2 * N_beta(X) / X^2 -> K_beta(2, 1)
    X_cnt = 1500
    print(f"  Residue interpolation Res_{{s=2}}(zeta +_beta zeta)(s) = K_beta(2,1) (lattice count X={X_cnt}):")
    for beta in [1.0, 1.5, 2.0, 3.0, 5.0, float("inf")]:
        K21 = float(np.real(mellin_kernel_K(beta, 2.0, 1.0)))
        if math.isinf(beta):
            cnt_pts = X_cnt * X_cnt
        else:
            xs = np.arange(1, X_cnt + 1, dtype=np.float64)
            rem = np.maximum(0.0, X_cnt**beta - xs**beta)
            ys = np.floor(rem ** (1.0 / beta) + 1e-12).astype(np.int64)
            cnt_pts = int(np.sum(ys))
        emp_res = 2.0 * cnt_pts / (X_cnt * X_cnt)
        assert abs(emp_res - K21) < 3e-3
        print(f"    beta={beta:4.1f}: exact K_beta(2,1) = {K21:.8f}  | 2*N_beta(X)/X^2 = {emp_res:.8f}")


# =============================================================================
# MISSION 4: ABC Quality as Geometric Curvature of the +1 Flow
# =============================================================================

def run_mission_4(data: Dict[str, np.ndarray], stormer_complete: Dict[int, List[int]]) -> None:
    print("\n" + "=" * 84)
    print("MISSION 4: ABC QUALITY AS GEOMETRIC CURVATURE OF THE +1 FLOW")
    print("=" * 84)

    N = N_MAX
    log_n = data["log_n"]
    log_rad = data["log_rad"]
    rad = data["rad"]
    spf = data["spf"]

    s_cur = slice(1, N + 1)
    s_nxt = slice(2, N + 2)
    ns = np.arange(1, N + 1, dtype=np.int64)

    d_log = log_n[s_cur] + log_n[s_nxt]
    d_rad = log_rad[s_cur] + log_rad[s_nxt]
    q1 = log_n[s_nxt] / d_rad
    kappa_plus = d_log / d_rad

    # Exact curvature-quality identity: kappa_+(n) = (2 - ln(1 + 1/n) / ln(n+1)) * q_1(n)
    rhs_identity = (2.0 - np.log1p(1.0 / ns.astype(np.float64)) / log_n[s_nxt]) * q1
    max_id_err = float(np.max(np.abs(kappa_plus - rhs_identity)))
    assert max_id_err < 1e-13, f"Curvature identity error: {max_id_err}"

    # Curvature spectrum statistics
    flat_mask = (rad[s_cur] == ns) & (rad[s_nxt] == ns + 1)
    n_flat = int(np.sum(flat_mask))
    assert float(np.max(np.abs(kappa_plus[flat_mask] - 1.0))) < 1e-14

    hits_gt1 = np.nonzero(q1 > 1.0)[0] + 1  # 1-indexed n
    hits_gt12 = np.nonzero(q1 > 1.2)[0] + 1
    hits_gt14 = np.nonzero(q1 > 1.4)[0] + 1

    print(f"[4A] Empirical +1 Curvature Spectrum across n = 1 .. {N:,}:")
    print(f"  Exact identity kappa_+(n) = (2 - ln(1+1/n)/ln(n+1)) * q_1(n): max_err = {max_id_err:.2e} (PASS)")
    print(f"  Flat jumps (kappa_+ = 1, n(n+1) squarefree): {n_flat:,d} / {N:,d} ({100*n_flat/N:.4f}%)")
    print(f"  Mean q_1(n)      = {float(np.mean(q1)):.6f}   | Median q_1(n) = {float(np.median(q1)):.6f}")
    print(f"  Mean kappa_+(n)  = {float(np.mean(kappa_plus)):.6f}   | Median kappa_+ = {float(np.median(kappa_plus)):.6f}")
    print(f"  ABC shortcut hits: q_1 > 1.0: {len(hits_gt1):,d} | q_1 > 1.2: {len(hits_gt12):d} | q_1 > 1.4: {len(hits_gt14):d}")

    # Quantile & histogram profile
    bins = [0.5, 0.55, 0.6, 0.7, 0.8, 0.9, 1.0, 1.1, 1.2, 1.4, 2.0]
    hist, _ = np.histogram(q1, bins=bins)
    print("  q_1(n) Histogram across [0.5, 2.0]:")
    for i in range(len(hist)):
        pct = 100.0 * hist[i] / N
        print(f"    [{bins[i]:.2f}, {bins[i+1]:.2f}): {hist[i]:7,d} ({pct:6.3f}%)")

    # Top 15 highest-curvature +1 jumps for n <= 10^6
    order = np.argsort(-q1)[:15]
    stormer_19_set = set(stormer_complete[19])
    in_g19_top15 = 0
    print(f"\n[4B] Top 15 Highest-Curvature +1 Jumps (1, n, n+1) for n <= {N:,}:")
    print(f"  {'Rank':>4} | {'n':>7} | {'q_1(n)':>8} | {'kappa_+':>8} | {'G_19?':>5} | Factorization of (n, n+1)")
    print("  " + "-" * 84)
    for rank, idx in enumerate(order, 1):
        n_val = int(idx + 1)
        fn = format_factorization(factorize_spf(n_val, spf))
        fn1 = format_factorization(factorize_spf(n_val + 1, spf))
        in19 = n_val in stormer_19_set
        if in19:
            in_g19_top15 += 1
        print(
            f"  {rank:4d} | {n_val:7d} | {q1[idx]:8.5f} | {kappa_plus[idx]:8.5f} | "
            f"{'YES' if in19 else 'no':>5} | ({fn}) -> ({fn1})"
        )
    print(f"  Synergy with Mission 1: {in_g19_top15}/15 of the top +1 ABC curvature spikes lie in G_19!")
    # Verify record for n <= 10^6 is n = 4374 (2 * 3^7 -> 5^4 * 7, q ~ 1.56789)
    assert int(order[0] + 1) == 4374

    # 4C. Unconditional Infinite Family with q_1(n) > 1 via LTE: n_m = 2^(3^(m-1))
    print("\n[4C] Unconditional Infinite Family of q_1(n) > 1 Jumps: n_m = 2^(3^(m-1)) (LTE Proof):")
    print("     For all m >= 2: 3^m | (2^(3^(m-1)) + 1) => rad(n(n+1)) <= 2*(n+1)/3^(m-1) < n+1 => q_1 > 1.")
    for m in [2, 3, 4, 5]:
        exp2 = 3 ** (m - 1)
        n_m = 1 << exp2
        c_m = n_m + 1
        # Verify exact LTE divisibility: 3^m || (n_m + 1)
        assert c_m % (3**m) == 0 and c_m % (3 ** (m + 1)) != 0
        # Guaranteed upper bound on rad(n_m * (n_m + 1)) without even factoring c_m
        rad_upper = 2 * (c_m // (3 ** (m - 1)))
        q_lower = math.log(c_m) / math.log(rad_upper)
        assert q_lower > 1.0
        if m <= 4:
            # Exact factorization for m = 2, 3, 4 (c_4 = 2^27 + 1 = 134,217,729)
            fc = factorize_int(c_m)
            rad_exact = 2 * math.prod(fc.keys())
            q_exact = math.log(c_m) / math.log(rad_exact)
            assert q_exact >= q_lower - 1e-12
            print(
                f"  m={m} (n=2^{exp2:2d}): v_3(n+1)={m}, exact q_1 = {q_exact:.6f} "
                f"(LTE lower bound {q_lower:.6f}), n+1 = {format_factorization(fc)}"
            )
        else:
            # For m=5 (n=2^81, 25 digits), factor algebraic cyclotomic factors Phi_6*Phi_18*Phi_54*Phi_162
            # Wait: 2^81 + 1 = (2^27 + 1) * (2^54 - 2^27 + 1), both easily factorable!
            f1 = factorize_int((1 << 27) + 1)
            f2 = factorize_int((1 << 54) - (1 << 27) + 1)
            all_ps = set(f1.keys()) | set(f2.keys()) | {2}
            rad_exact = math.prod(all_ps)
            q_exact = math.log(c_m) / math.log(rad_exact)
            assert q_exact >= q_lower - 1e-12
            print(
                f"  m={m} (n=2^{exp2:2d}): v_3(n+1)={m}, exact q_1 = {q_exact:.6f} "
                f"(LTE lower bound {q_lower:.6f}), |supp(n(n+1))|={len(all_ps)}"
            )

    # 4D. Famous Benchmark High-Quality ABC Triples in Prime-Lattice Geometry
    print("\n[4D] Famous High-Quality ABC Triples as Prime-Lattice Orthogonal Compression:")
    benchmarks = [
        ("Reyssat (1987, record)", {2: 1}, {3: 10, 109: 1}, {23: 5}),
        ("de Weger 1 (1987)", {11: 2}, {3: 2, 5: 6, 7: 3}, {2: 21, 23: 1}),
        ("de Weger 2 (1987)", {19: 1, 1307: 1}, {7: 1, 29: 2, 31: 8}, {2: 8, 3: 22, 5: 4}),
        ("Nitaj (1993)", {283: 1}, {5: 11, 13: 2}, {2: 8, 3: 8, 17: 3}),
        ("Berkenbosch (a=1, G_7)", {}, {2: 1, 3: 7}, {5: 4, 7: 1}),
        ("Lando (a=1)", {}, {2: 4, 3: 7, 547: 1}, {5: 8, 7: 2}),
        ("Max G_19 Stormer (a=1)", {}, factorize_int(11859210), factorize_int(11859211)),
    ]
    print(
        f"  {'Triple':<24} | {'||c||_log':>9} | {'||abc||_rad':>11} | "
        f"{'q(a,b,c)':>8} | {'l1/l0 comp':>10} | {'|supp|'}"
    )
    print("  " + "-" * 84)
    for name, va, vb, vc in benchmarks:
        a, b, c = vec_to_int(va), vec_to_int(vb), vec_to_int(vc)
        assert a + b == c, f"{name}: {a} + {b} != {c}"
        # Verify strict pairwise orthogonality in P
        assert vec_inner(va, vb) == 0 and vec_inner(vb, vc) == 0 and vec_inner(vc, va) == 0
        norm_c = math.log(c)
        norm_abc = math.log(a) + math.log(b) + math.log(c)
        rad_abc = sum(math.log(p) for p in (set(va) | set(vb) | set(vc)))
        q_val = norm_c / rad_abc
        comp_ratio = norm_abc / rad_abc
        supp_size = len(set(va) | set(vb) | set(vc))
        print(
            f"  {name:<24} | {norm_c:9.4f} | {rad_abc:11.4f} | "
            f"{q_val:8.5f} | {comp_ratio:10.5f} | {supp_size:2d}"
        )


def main() -> None:
    t0 = time.perf_counter()
    data = build_prime_lattice_arrays(N_MAX)
    t_sieve = time.perf_counter() - t0
    print(f"Prime-lattice sieve built up to N = {N_MAX:,} in {t_sieve:.3f}s.\n")

    stormer_complete = run_mission_1(data)
    run_mission_2()
    run_mission_3()
    run_mission_4(data, stormer_complete)

    total_t = time.perf_counter() - t0
    print("\n" + "=" * 84)
    print(f"ALL ASSERTIONS PASSED (exit 0). Total runtime: {total_t:.2f}s.")
    print("=" * 84)


if __name__ == "__main__":
    main()
