"""
Round 6 (Path 3A) — Exact Hecke-Character Fourier Spectrum of Smooth Reduced Forms S_B in Cl(-kN)
==================================================================================================
Directly measures whether S_B = { (a, b, c) in Cl(-kN) : a is B-smooth } is Fourier-sparse
(concentrated on genus / low-order / small-prime-aligned Hecke characters) or Fourier-flat
(random-subset scaling L_1(S_B) ~ sqrt(delta * h), killing naive L^1 Fourier derandomization).

Implements:
  1. Unconditional exact enumeration of Cl(-kN) via Minkowski prime-form closure (verified
     against brute-force form enumeration & exact Dirichlet character sum on small D).
  2. Exact Sylow p-group decomposition Cl(-kN) = Z/d_1 Z x ... x Z/d_r Z with exact
     coordinates for every reduced form g in Cl(-kN).
  3. Exact multi-dimensional DFT (numpy.fft.fftn) giving exact Hecke-character Fourier
     coefficients f_hat(psi) = (1/h) sum_{g in S_B} conj(psi(g)) for ALL h characters psi!
  4. Matched-density controls: both unstructured random subsets AND inversion-symmetric
     random subsets (g in R <=> g^{-1} in R, matching the real-even symmetry of S_B).
  5. Sharp diagnostics across 14b..30b balanced semiprimes (h ~ 12 .. 15,000) and
     B = L_N[1/2, c] for c in {0.5, 0.7, 1.0}:
       - Exact L_1(S_B) / L_1(Random_delta) and L_1(S_B) / L_1(SymRandom_delta)
       - Log-log scaling of L_1(S_B)/delta vs h(Delta) and L_1(S_B)/sqrt(delta*(1-delta)) vs h(Delta)
       - L^2 energy & L^1 mass on genus characters (ord=2), low-order characters (ord <= ln h),
         and top-k Fourier coefficients
       - Exact correlation between f_hat(psi) and the truncated B-smooth Hecke Euler product
         L_B(s, psi) at s = 1 and at the Hildebrand-Tenenbaum saddle point s = alpha(X, B).
"""

import math
import time
import importlib.util
import pathlib
from typing import List, Tuple, Dict, Optional

import numpy as np


# =============================================================================
# 0. REUSE CLASS-GROUP PRIMITIVES FROM OPEN DOOR 4 (DRY)
# =============================================================================

def _load_sibling(filename: str, modname: str):
    path = pathlib.Path(__file__).with_name(filename)
    spec = importlib.util.spec_from_file_location(modname, path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


_open4 = _load_sibling("open4-classgroup-derand.py", "open4_path3a")

is_prime = _open4.is_prime
next_prime = _open4.next_prime
tonelli_shanks = _open4.tonelli_shanks
primes_up_to = _open4.primes_up_to
legendre = _open4.legendre
qform_identity = _open4.qform_identity
qform_reduce = _open4.qform_reduce
qform_inverse = _open4.qform_inverse
qform_compose = _open4.qform_compose
qform_pow = _open4.qform_pow
make_balanced_semiprime = _open4.make_balanced_semiprime


def kronecker_symbol(a: int, n: int) -> int:
    """Exact Kronecker symbol (a / n) for integer a and positive integer n."""
    if n == 0:
        return 1 if abs(a) == 1 else 0
    if n == 1:
        return 1
    # Strip factors of 2
    res = 1
    if (n & 1) == 0:
        if (a & 1) == 0:
            return 0
        tz = (n & -n).bit_length() - 1
        n >>= tz
        if (tz & 1) == 1 and (a & 7) in (3, 5):
            res = -res
    # Odd part: Jacobi symbol
    a %= n
    while a != 0:
        while (a & 1) == 0:
            a >>= 1
            if (n & 7) in (3, 5):
                res = -res
        a, n = n, a
        if (a & 3) == 3 and (n & 3) == 3:
            res = -res
        a %= n
    return res if n == 1 else 0


def exact_dirichlet_class_number(delta: int) -> int:
    """Exact Dirichlet class number formula for small fundamental delta < -4."""
    D = -delta
    s = 0
    for x in range(1, D):
        s += x * kronecker_symbol(delta, x)
    assert s % D == 0
    return -s // D


def brute_force_reduced_forms(delta: int) -> List[Tuple[int, int, int]]:
    """Brute-force enumeration of ALL primitive reduced forms for small |delta| <= 2^19."""
    D = -delta
    a_max = math.isqrt(D // 3)
    forms = []
    for a in range(1, a_max + 1):
        for b in range(-a + 1, a + 1):
            if ((b - D) & 1) != 0:
                continue
            num = b * b + D
            if num % (4 * a) != 0:
                continue
            c = num // (4 * a)
            if c < a:
                continue
            if a == c and b < 0:
                continue
            if math.gcd(math.gcd(a, abs(b)), c) != 1:
                continue
            forms.append((a, b, c))
    return forms


# =============================================================================
# 1. UNCONDITIONAL MINKOWSKI-CLOSED ENUMERATION OF Cl(Delta)
# =============================================================================

def enumerate_class_group(delta: int) -> Tuple[List[Tuple[int, int, int]], Dict[int, Tuple[int, int, int]]]:
    """
    Unconditionally enumerate EVERY primitive reduced form in Cl(delta) for fundamental
    delta = -D < 0 (delta === 1 mod 4) via Minkowski prime-form closure up to sqrt(D/3).
    Returns (all_forms_list, prime_forms_dict).
    """
    assert delta < -4 and (delta & 3) == 1
    D = -delta
    mink = math.isqrt(D // 3)
    id_f = qform_identity(delta)
    H_set = {id_f}
    H_list = [id_f]
    prime_forms: Dict[int, Tuple[int, int, int]] = {}

    def add_generator(g: Tuple[int, int, int]):
        if g in H_set:
            return
        # Find smallest order k such that g^k in H_set
        pows = [g]
        cur = g
        while True:
            cur = qform_compose(cur, g, delta)
            if cur in H_set:
                break
            pows.append(cur)
        base_n = len(H_list)
        for gp in pows:
            for i in range(base_n):
                nf = qform_compose(H_list[i], gp, delta)
                if nf not in H_set:
                    H_set.add(nf)
                    H_list.append(nf)

    # Prime 2 (splits iff delta === 1 mod 8; inert iff delta === 5 mod 8)
    if (delta & 7) == 1:
        f2 = qform_reduce(2, 1, (1 - delta) >> 3)
        prime_forms[2] = f2
        add_generator(f2)

    # All odd primes p <= sqrt(D/3)
    for p in primes_up_to(mink):
        if p == 2:
            continue
        if D % p == 0:
            # Ramified prime dividing fundamental delta: (p, p, (p^2 - delta)/(4p))
            fp = qform_reduce(p, p, (p * p - delta) // (4 * p))
            prime_forms[p] = fp
            add_generator(fp)
        else:
            r = tonelli_shanks(delta % p, p)
            if r is not None and r != 0:
                bp = r if (r & 1) == 1 else (p - r)
                fp = qform_reduce(p, bp, (bp * bp - delta) // (4 * p))
                prime_forms[p] = fp
                add_generator(fp)

    return H_list, prime_forms


# =============================================================================
# 2. EXACT ABELIAN GROUP DECOMPOSITION Cl(Delta) = Z/d_1 Z x ... x Z/d_r Z
# =============================================================================

def factor_small_int(n: int) -> Dict[int, int]:
    fac: Dict[int, int] = {}
    d = 2
    while d * d <= n:
        if n % d == 0:
            e = 0
            while n % d == 0:
                n //= d
                e += 1
            fac[d] = e
        d += 1 if d == 2 else 2
    if n > 1:
        fac[n] = fac.get(n, 0) + 1
    return fac


def decompose_sylow_p_group(
    sylow_elems: List[Tuple[int, int, int]],
    ell: int,
    delta: int,
) -> Tuple[List[int], List[Tuple[int, int, int]], Dict[Tuple[int, int, int], Tuple[int, ...]]]:
    """
    Exact decomposition of a finite abelian ell-group into cyclic factors
    Z/ell^{a_1}Z x ... x Z/ell^{a_t}Z, returning:
      (orders_list, generators_list, coord_map: elem -> (c_1, ..., c_t)).
    """
    id_f = qform_identity(delta)
    target_sz = len(sylow_elems)
    if target_sz == 1:
        return [], [], {id_f: ()}

    # Exact order of every element in the ell-group
    orders_map: Dict[Tuple[int, int, int], int] = {}
    for g in sylow_elems:
        cur = g
        ord_g = 1
        while cur != id_f:
            cur = qform_pow(cur, ell, delta)
            ord_g *= ell
        orders_map[g] = ord_g

    # Maintain generated subgroup S with exact coordinates
    basis_orders: List[int] = []
    basis_gens: List[Tuple[int, int, int]] = []
    S_coords: Dict[Tuple[int, int, int], Tuple[int, ...]] = {id_f: ()}

    while len(S_coords) < target_sz:
        # Pick y in G \ S maximizing its quotient order in G / S!
        best_y = None
        best_qord = 0
        best_power_in_S = id_f
        for y in sylow_elems:
            if y in S_coords:
                continue
            cur = y
            qord = 1
            while cur not in S_coords:
                cur = qform_pow(cur, ell, delta)
                qord *= ell
            if qord > best_qord or (qord == best_qord and orders_map[y] < orders_map[best_y]):
                best_qord = qord
                best_y = y
                best_power_in_S = cur

        # Correct y so x_new^{best_qord} == id_f and <x_new> cap S == {id_f}:
        # Since basis_orders are non-increasing and best_qord is maximal in G/S,
        # every coordinate c_i of y^{best_qord} in S is divisible by best_qord!
        s_coord = S_coords[best_power_in_S]
        x_new = best_y
        for gen, c_i in zip(basis_gens, s_coord):
            assert c_i % best_qord == 0, f"p-group divisibility failed: {c_i} not div by {best_qord}"
            shift = c_i // best_qord
            if shift:
                x_new = qform_compose(x_new, qform_pow(gen, -shift, delta), delta)

        assert qform_pow(x_new, best_qord, delta) == id_f
        # Expand S_coords by <x_new>
        new_S: Dict[Tuple[int, int, int], Tuple[int, ...]] = {}
        x_pows = [id_f]
        for _ in range(best_qord - 1):
            x_pows.append(qform_compose(x_pows[-1], x_new, delta))
        for elem, coord in S_coords.items():
            for j, xp in enumerate(x_pows):
                nf = qform_compose(elem, xp, delta)
                new_S[nf] = coord + (j,)
        S_coords = new_S
        basis_orders.append(best_qord)
        basis_gens.append(x_new)

    assert len(S_coords) == target_sz
    return basis_orders, basis_gens, S_coords


def decompose_class_group(
    forms: List[Tuple[int, int, int]],
    delta: int,
) -> Tuple[List[int], List[Tuple[int, int, int]], Dict[Tuple[int, int, int], Tuple[int, ...]]]:
    """
    Exact decomposition Cl(delta) = Z/d_1 Z x ... x Z/d_r Z (prime-power cyclic factors)
    with exact coordinate lookup for every reduced form in Cl(delta).
    """
    h = len(forms)
    if h == 1:
        return [1], [forms[0]], {forms[0]: (0,)}

    h_fac = factor_small_int(h)
    all_orders: List[int] = []
    all_gens: List[Tuple[int, int, int]] = []
    sylow_data = []

    for ell, e in sorted(h_fac.items()):
        pk = ell ** e
        cof = h // pk
        inv_cof = pow(cof % pk, -1, pk)
        proj_exp = cof * inv_cof  # === 1 (mod pk), === 0 (mod cof)
        sylow_set = {qform_pow(g, cof, delta) for g in forms}
        assert len(sylow_set) == pk, f"Sylow {ell}-subgroup size mismatch: {len(sylow_set)} != {pk}"
        ords, gens, coords = decompose_sylow_p_group(list(sylow_set), ell, delta)
        all_orders.extend(ords)
        all_gens.extend(gens)
        sylow_data.append((proj_exp, coords))

    # Map every element g in forms to its exact concatenated coordinate tuple!
    full_coords: Dict[Tuple[int, int, int], Tuple[int, ...]] = {}
    for g in forms:
        tup: Tuple[int, ...] = ()
        for proj_exp, coords in sylow_data:
            g_proj = qform_pow(g, proj_exp, delta)
            tup = tup + coords[g_proj]
        full_coords[g] = tup

    assert len(set(full_coords.values())) == h, "Coordinate bijection failed!"
    return all_orders, all_gens, full_coords


# =============================================================================
# 3. EXACT MULTI-D DFT, RANDOM CONTROLS & HECKE EULER-PRODUCT CORRELATION
# =============================================================================

def is_B_smooth(a: int, smooth_primes: List[int]) -> bool:
    rem = a
    for p in smooth_primes:
        while rem % p == 0:
            rem //= p
        if rem == 1:
            return True
    return rem == 1


def compute_character_orders_grid(shape: List[int]) -> np.ndarray:
    """Return integer array of exact character orders ord(psi_{k_1,...,k_r}) on the DFT grid."""
    ords = np.ones(shape, dtype=np.int64)
    for axis, d in enumerate(shape):
        ks = np.arange(d, dtype=np.int64)
        ax_ord = np.array([d // math.gcd(int(k), d) for k in ks], dtype=np.int64)
        bshape = [1] * len(shape)
        bshape[axis] = d
        ords = np.lcm(ords, ax_ord.reshape(bshape))
    return ords


def compute_euler_product_grid(
    shape: List[int],
    coords: Dict[Tuple[int, int, int], Tuple[int, ...]],
    prime_forms: Dict[int, Tuple[int, int, int]],
    delta: int,
    B: int,
    s_val: float,
) -> np.ndarray:
    """
    Evaluate the exact truncated B-smooth primitive-ideal Hecke Euler product
      L_B(s, psi) = prod_{p <= B, splits} (1 - p^{-2s}) / (1 - 2*Re(psi(p_p))*p^{-s} + p^{-2s})
                    * prod_{p <= B, p|Delta} (1 + psi(p_p)*p^{-s})
    simultaneously for ALL h characters psi on the multi-D DFT grid!
    """
    D = -delta
    # Precompute 2*pi*k/d along each axis
    grids = np.meshgrid(*[2.0 * math.pi * np.arange(d) / d for d in shape], indexing="ij")
    log_L = np.zeros(shape, dtype=np.float64)
    sign_L = np.ones(shape, dtype=np.float64)

    for p in primes_up_to(B):
        fp = prime_forms.get(p)
        if fp is None:
            continue
        c_tup = coords[fp]
        # Phase theta(psi) = sum_m c_m * (2*pi*k_m / d_m)
        theta = np.zeros(shape, dtype=np.float64)
        for m_idx, cm in enumerate(c_tup):
            if cm:
                theta += cm * grids[m_idx]
        cos_t = np.cos(theta)
        ps = p ** (-s_val)
        p2s = ps * ps

        if D % p == 0:
            # Ramified: factor = 1 + cos(theta) * p^{-s} (cos_t in {+1, -1})
            fac = 1.0 + cos_t * ps
            sign_L *= np.sign(fac)
            log_L += np.log(np.maximum(np.abs(fac), 1e-30))
        else:
            # Splitting: factor = (1 - p^{-2s}) / (1 - 2*cos(theta)*p^{-s} + p^{-2s})
            denom = np.maximum(1.0 - 2.0 * cos_t * ps + p2s, 1e-30)
            log_L += math.log(1.0 - p2s) - np.log(denom)

    return sign_L * np.exp(log_L)


def analyze_class_group_fourier(
    N: int,
    c_values: Tuple[float, ...] = (0.5, 0.7, 1.0),
    n_rand_trials: int = 8,
    rng_seed: int = 42,
) -> dict:
    """
    Full exact Fourier analysis of S_B subset Cl(-kN) for fundamental Delta = -kN === 1 (mod 4)
    (choosing smallest k in {1, 3} such that -k*N === 1 mod 4, so k=1 if N===3 mod 4 else k=3).
    """
    t0 = time.perf_counter()
    # Pick fundamental discriminant Delta = -k*N === 1 (mod 4) with minimal k in {1, 3, 7}
    k = 1 if ((-N) & 3) == 1 else 3
    if math.gcd(k, N) > 1:
        k = 7 if ((-7 * N) & 3) == 1 else 11
    delta = -k * N
    D = -delta

    forms, prime_forms = enumerate_class_group(delta)
    h = len(forms)
    shape, _gens, coords = decompose_class_group(forms, delta)

    # Precompute character orders and inversion pairs for symmetric random control
    char_ords = compute_character_orders_grid(shape)
    non_triv_mask = char_ords > 1
    genus_mask = char_ords == 2
    low_ord_bound = max(4, int(math.floor(math.log(max(h, 2)))))
    low_ord_mask = (char_ords > 1) & (char_ords <= low_ord_bound)

    # Partition forms into inversion orbits: fixed points (order <= 2) and conjugate pairs {g, g^{-1}}
    ambig_coords = []
    pair_coords = []
    seen_f = set()
    for f in forms:
        if f in seen_f:
            continue
        inv_f = qform_inverse(f)
        seen_f.add(f)
        if inv_f == f:
            ambig_coords.append(coords[f])
        else:
            seen_f.add(inv_f)
            pair_coords.append((coords[f], coords[inv_f]))

    lnN = math.log(N)
    L_half = math.exp(math.sqrt(lnN * math.log(lnN)))
    rng = np.random.default_rng(rng_seed + N % 100000)

    results_by_c = {}
    for c_exp in c_values:
        B = max(5, int(round(L_half ** c_exp)))
        sm_primes = primes_up_to(B)

        # Build exact indicator tensor of S_B on Cl(Delta)
        ind = np.zeros(shape, dtype=np.float64)
        n_smooth = 0
        n_smooth_ambig = 0
        for f in forms:
            if is_B_smooth(f[0], sm_primes):
                ind[coords[f]] = 1.0
                n_smooth += 1
                if qform_inverse(f) == f:
                    n_smooth_ambig += 1

        delta_dens = n_smooth / h
        # Exact multi-D DFT: f_hat(psi) = (1/h) sum_{g in S_B} conj(psi(g))
        f_hat = np.fft.fftn(ind) / h

        # Exact self-checks: Parseval & real-even inversion symmetry!
        max_imag = float(np.max(np.abs(f_hat.imag)))
        assert max_imag < 1e-10, f"Inversion symmetry broken: max_imag={max_imag}"
        f_real = f_hat.real
        l2_nt = float(np.sum(f_real[non_triv_mask] ** 2))
        assert abs(l2_nt - delta_dens * (1.0 - delta_dens)) < 1e-9, "Parseval mismatch!"

        abs_nt = np.abs(f_real[non_triv_mask])
        L1_SB = float(np.sum(abs_nt))
        Linf_SB = float(np.max(abs_nt)) if len(abs_nt) > 0 else 0.0
        L2_tot = max(l2_nt, 1e-30)

        # Concentration breakdowns
        genus_l2_frac = float(np.sum(f_real[genus_mask] ** 2)) / L2_tot
        genus_l1_frac = float(np.sum(np.abs(f_real[genus_mask]))) / max(L1_SB, 1e-30)
        low_l2_frac = float(np.sum(f_real[low_ord_mask] ** 2)) / L2_tot
        low_l1_frac = float(np.sum(np.abs(f_real[low_ord_mask]))) / max(L1_SB, 1e-30)

        sorted_abs = np.sort(abs_nt)[::-1]
        top1_l2 = float(sorted_abs[0] ** 2) / L2_tot if len(sorted_abs) >= 1 else 0.0
        top5_l2 = float(np.sum(sorted_abs[:5] ** 2)) / L2_tot
        top10_l2 = float(np.sum(sorted_abs[:10] ** 2)) / L2_tot
        top1pct = max(1, int(math.ceil(0.01 * max(1, h - 1))))
        top1pct_l2 = float(np.sum(sorted_abs[:top1pct] ** 2)) / L2_tot
        # Effective support size (inverse participation ratio / entropy-like L1^2 / L2^2)
        eff_supp_frac = (L1_SB * L1_SB) / max(L2_tot * max(1, h - 1), 1e-30)

        # Matched-density controls (unstructured random AND inversion-symmetric random!)
        rand_L1s = []
        sym_L1s = []
        sym_Linfs = []
        n_pairs_needed = (n_smooth - n_smooth_ambig) // 2
        for _ in range(n_rand_trials):
            # Unstructured random subset of exact size n_smooth
            r_flat = np.zeros(h, dtype=np.float64)
            chosen = rng.choice(h, size=n_smooth, replace=False)
            r_flat[chosen] = 1.0
            rh = np.fft.fftn(r_flat.reshape(shape)) / h
            rand_L1s.append(float(np.sum(np.abs(rh[non_triv_mask]))))

            # Inversion-symmetric random subset with exact same (n_smooth_ambig, n_pairs_needed)
            s_arr = np.zeros(shape, dtype=np.float64)
            if n_smooth_ambig > 0 and len(ambig_coords) >= n_smooth_ambig:
                for idx_a in rng.choice(len(ambig_coords), size=n_smooth_ambig, replace=False):
                    s_arr[ambig_coords[idx_a]] = 1.0
            if n_pairs_needed > 0 and len(pair_coords) >= n_pairs_needed:
                for idx_p in rng.choice(len(pair_coords), size=n_pairs_needed, replace=False):
                    c1, c2 = pair_coords[idx_p]
                    s_arr[c1] = 1.0
                    s_arr[c2] = 1.0
            sh = np.fft.fftn(s_arr) / h
            sh_nt = np.abs(sh.real[non_triv_mask])
            sym_L1s.append(float(np.sum(sh_nt)))
            sym_Linfs.append(float(np.max(sh_nt)) if len(sh_nt) > 0 else 0.0)

        L1_rand = sum(rand_L1s) / len(rand_L1s)
        L1_sym = sum(sym_L1s) / len(sym_L1s)
        Linf_sym = sum(sym_Linfs) / len(sym_Linfs)

        # Truncated B-smooth Hecke Euler product comparison at s = 1 and saddle point s = alpha!
        X = math.sqrt(D / 3.0)
        u_val = max(1.01, math.log(X) / math.log(max(2.0, B)))
        alpha_ht = max(0.55, 1.0 - math.log(max(1.1, u_val * math.log(u_val + 1.0))) / math.log(max(3.0, B)))

        L_euler_1 = compute_euler_product_grid(shape, coords, prime_forms, delta, B, s_val=1.0)
        L_euler_a = compute_euler_product_grid(shape, coords, prime_forms, delta, B, s_val=alpha_ht)

        nt_f = f_real[non_triv_mask]
        nt_e1 = L_euler_1[non_triv_mask]
        nt_ea = L_euler_a[non_triv_mask]

        def pearson(x: np.ndarray, y: np.ndarray) -> float:
            if len(x) < 3:
                return 0.0
            xm = x - np.mean(x)
            ym = y - np.mean(y)
            den = float(np.sqrt(np.sum(xm * xm) * np.sum(ym * ym)))
            return float(np.sum(xm * ym)) / den if den > 1e-30 else 0.0

        corr_signed_s1 = pearson(nt_f, nt_e1)
        corr_signed_sa = pearson(nt_f, nt_ea)
        corr_abs_sa = pearson(np.abs(nt_f), np.abs(nt_ea))

        # Check sign of top-5 Fourier coefficients (are top peaks POSITIVE as predicted by Euler saddle?)
        top5_idx = np.argsort(np.abs(nt_f))[::-1][:5]
        top5_pos = int(np.sum(nt_f[top5_idx] > 0))
        top5_mean_euler_ratio = float(np.mean(nt_ea[top5_idx]) / max(float(np.mean(nt_ea)), 1e-30))

        results_by_c[c_exp] = dict(
            B=B,
            n_smooth=n_smooth,
            delta=delta_dens,
            L1_SB=L1_SB,
            L1_rand=L1_rand,
            L1_sym=L1_sym,
            ratio_rand=L1_SB / max(L1_rand, 1e-30),
            ratio_sym=L1_SB / max(L1_sym, 1e-30),
            L1_over_delta=L1_SB / max(delta_dens, 1e-30),
            L1_over_sqrt_d=L1_SB / max(math.sqrt(delta_dens * (1.0 - delta_dens)), 1e-30),
            Linf_SB=Linf_SB,
            Linf_over_sym=Linf_SB / max(Linf_sym, 1e-30),
            genus_l2=genus_l2_frac,
            genus_l1=genus_l1_frac,
            low_l2=low_l2_frac,
            low_l1=low_l1_frac,
            top1_l2=top1_l2,
            top5_l2=top5_l2,
            top10_l2=top10_l2,
            top1pct_l2=top1pct_l2,
            eff_supp_frac=eff_supp_frac,
            alpha_ht=alpha_ht,
            corr_signed_s1=corr_signed_s1,
            corr_signed_sa=corr_signed_sa,
            corr_abs_sa=corr_abs_sa,
            top5_pos=top5_pos,
            top5_euler_ratio=top5_mean_euler_ratio,
        )

    return dict(
        N=N,
        bits=N.bit_length(),
        k=k,
        delta=delta,
        h=h,
        shape=shape,
        n_genus=int(np.sum(genus_mask)),
        low_ord_bound=low_ord_bound,
        results=results_by_c,
        time_s=time.perf_counter() - t0,
    )


# =============================================================================
# 4. MAIN VERIFICATION & SCALING AUDITS
# =============================================================================

def audit_1_exact_enumeration_and_genus_checks():
    print("=" * 108)
    print("AUDIT 1: EXACT ENUMERATION, SYLOW DECOMPOSITION, DIRICHLET CLASS NUMBER & GENUS THEORY CHECKS")
    print("=" * 108)
    for bits in (14, 16, 18):
        p, q, N = make_balanced_semiprime(bits)
        k = 1 if ((-N) & 3) == 1 else 3
        delta = -k * N
        forms_m, _ = enumerate_class_group(delta)
        forms_bf = brute_force_reduced_forms(delta)
        h_dir = exact_dirichlet_class_number(delta)
        assert len(forms_m) == len(forms_bf) == h_dir, f"Mismatch: {len(forms_m)} vs {len(forms_bf)} vs {h_dir}"
        assert set(forms_m) == set(forms_bf)
        shape, _gens, coords = decompose_class_group(forms_m, delta)
        ords = compute_character_orders_grid(shape)
        n_genus = int(np.sum(ords == 2))
        # Gauss Genus Theory: |Cl(delta)[2]| = 2^{omega(D) - 1} for squarefree odd D === 3 mod 4
        n_odd_primes = len(factor_small_int(-delta))
        expected_genus = (1 << (n_odd_primes - 1)) - 1
        assert n_genus == expected_genus, f"Genus count mismatch: {n_genus} != {expected_genus}"
        print(
            f"  [PASS] {bits}-bit N={p}*{q}, Delta=-{k}*N={delta}: "
            f"h={h_dir} (Minkowski == BruteForce == Dirichlet), Cl = {'x'.join(f'Z/{d}' for d in shape)}, "
            f"genus chars = {n_genus} (Gauss exact = {expected_genus})"
        )


def audit_2_fourier_spectrum_14b_to_30b():
    print("\n" + "=" * 108)
    print("AUDIT 2: EXACT HECKE-CHARACTER FOURIER SPECTRUM OF S_B subset Cl(-kN) (14b -> 30b, h up to ~15,000)")
    print("=" * 108)

    c_values = (0.4, 0.5, 0.7, 1.0)
    bit_list = (14, 16, 18, 20, 22, 24, 26, 28, 30, 32)
    all_runs = []

    for bits in bit_list:
        p, q, N = make_balanced_semiprime(bits)
        run = analyze_class_group_fourier(N, c_values=c_values, n_rand_trials=8)
        all_runs.append(run)
        grp_str = "x".join(str(d) for d in run["shape"])
        mod8 = run["delta"] & 7
        print(
            f"  [{bits:2d}b] N={p}*{q} | k={run['k']} (D={mod8}m8) | h={run['h']:5d} | Cl=({grp_str}) | "
            f"genus={run['n_genus']} | done in {run['time_s']:.3f}s"
        )

    for c_exp in c_values:
        print("\n" + "-" * 108)
        print(f"SPECTRUM TABLE FOR B = L_N[1/2, c={c_exp:.1f}]  (Exact multi-D DFT over ALL h Hecke characters)")
        print("-" * 108)
        print(
            f"{'bits':>4s} | {'h':>5s} | {'B':>3s} | {'delta':>6s} | "
            f"{'L1(S_B)':>7s} | {'L1/Rnd':>6s} | {'L1/Sym':>6s} | {'Linf/Sym':>8s} | "
            f"{'GenL2%':>6s} | {'LowL2%':>6s} | {'Top1%L2':>7s} | {'EffSup%':>7s} | {'r(f,L_a)':>8s}"
        )
        print("-" * 108)
        for run in all_runs:
            r = run["results"][c_exp]
            print(
                f"{run['bits']:4d} | {run['h']:5d} | {r['B']:3d} | {r['delta']:6.3f} | "
                f"{r['L1_SB']:7.2f} | {r['ratio_rand']:6.3f} | {r['ratio_sym']:6.3f} | {r['Linf_over_sym']:8.2f} | "
                f"{100*r['genus_l2']:5.2f}% | {100*r['low_l2']:5.2f}% | {100*r['top1pct_l2']:6.2f}% | "
                f"{100*r['eff_supp_frac']:6.2f}% | {r['corr_signed_sa']:+8.4f}"
            )

    # Empirical log-log scaling fits across 18b..32b (filtering non-degenerate 0 < delta < 1!)
    print("\n" + "=" * 108)
    print("AUDIT 3: EMPIRICAL LOG-LOG SCALING FITS vs h(Delta) (18b -> 32b) & HECKE EULER-PRODUCT ALIGNMENT")
    print("=" * 108)

    def ols_slope(xs, ys):
        mx, my = sum(xs) / len(xs), sum(ys) / len(ys)
        return sum((x - mx) * (y - my) for x, y in zip(xs, ys)) / sum((x - mx) ** 2 for x in xs)

    for c_exp in c_values:
        fit_runs = [
            r for r in all_runs
            if r["bits"] >= 18 and 0.001 < r["results"][c_exp]["delta"] < 0.999
        ]
        log_h = [math.log(r["h"]) for r in fit_runs]
        y_l1_d = [math.log(r["results"][c_exp]["L1_over_delta"]) for r in fit_runs]
        y_l1_norm = [math.log(r["results"][c_exp]["L1_over_sqrt_d"]) for r in fit_runs]
        y_sym_norm = [
            math.log(r["results"][c_exp]["L1_sym"] / math.sqrt(r["results"][c_exp]["delta"] * (1.0 - r["results"][c_exp]["delta"])))
            for r in fit_runs
        ]
        y_linf_norm = [
            math.log(r["results"][c_exp]["Linf_SB"] / math.sqrt(r["results"][c_exp]["delta"] * (1.0 - r["results"][c_exp]["delta"])))
            for r in fit_runs
        ]

        mean_ratio_sym = sum(r["results"][c_exp]["ratio_sym"] for r in fit_runs) / len(fit_runs)
        mean_corr_sa = sum(r["results"][c_exp]["corr_signed_sa"] for r in fit_runs) / len(fit_runs)
        mean_corr_s1 = sum(r["results"][c_exp]["corr_signed_s1"] for r in fit_runs) / len(fit_runs)
        mean_top5_pos = sum(r["results"][c_exp]["top5_pos"] for r in fit_runs) / len(fit_runs)
        mean_top5_eul = sum(r["results"][c_exp]["top5_euler_ratio"] for r in fit_runs) / len(fit_runs)

        print(f"  [c = {c_exp:.1f}] (n={len(fit_runs)} non-degenerate points, h={fit_runs[0]['h']}..{fit_runs[-1]['h']})")
        print(f"    Slope of log(L1(S_B) / sqrt(delta*(1-delta))) vs log(h): {ols_slope(log_h, y_l1_norm):+.4f}  (SymRandom control = {ols_slope(log_h, y_sym_norm):+.4f}, exact flat theory = +0.5000)")
        print(f"    Slope of log(L1(S_B) / delta)                 vs log(h): {ols_slope(log_h, y_l1_d):+.4f}  (> 0.5000 because delta^-0.5 also grows with h!)")
        print(f"    Slope of log(Linf(S_B)/sqrt(delta*(1-delta))) vs log(h): {ols_slope(log_h, y_linf_norm):+.4f}  (Flat random theory ~ -0.5000 + log-factor)")
        print(f"    Mean L1(S_B) / L1(SymRandom): {mean_ratio_sym:.4f} | Mean signed Pearson r(f_hat, L_B(alpha,psi)) = {mean_corr_sa:+.4f} (at s=1: {mean_corr_s1:+.4f})")
        print(f"    Top-5 peaks positive: {mean_top5_pos:.2f}/5.00 | Top-5 mean Euler-product boost L_B(alpha,psi)/avg = {mean_top5_eul:.2f}x")
    return all_runs


def audit_4_multi_seed_26b():
    """Confirm findings are not a single-seed artifact across 10 distinct 26-bit balanced semiprimes."""
    print("\n" + "=" * 108)
    print("AUDIT 4: 10-SEMIPRIME MULTI-SEED STABILITY AUDIT AT 26 BITS (B = L_N[1/2, 0.7])")
    print("=" * 108)
    ratios_sym = []
    ratios_rnd = []
    linf_ratios = []
    corrs = []
    top1pcts = []
    eff_supps = []

    for seed in range(10):
        p, q, N = make_balanced_semiprime(26, seed_idx=seed)
        run = analyze_class_group_fourier(N, c_values=(0.7,), n_rand_trials=6, rng_seed=100 + seed)
        r = run["results"][0.7]
        ratios_sym.append(r["ratio_sym"])
        ratios_rnd.append(r["ratio_rand"])
        linf_ratios.append(r["Linf_over_sym"])
        corrs.append(r["corr_signed_sa"])
        top1pcts.append(100.0 * r["top1pct_l2"])
        eff_supps.append(100.0 * r["eff_supp_frac"])
        print(
            f"  seed={seed}: h={run['h']:4d} (k={run['k']}) B={r['B']:2d} delta={r['delta']:.3f} | "
            f"L1/Sym={r['ratio_sym']:.3f} L1/Rnd={r['ratio_rand']:.3f} | "
            f"Linf/Sym={r['Linf_over_sym']:.2f}x | Top1%L2={100*r['top1pct_l2']:5.2f}% | "
            f"EffSup={100*r['eff_supp_frac']:5.2f}% | r(f,L_a)={r['corr_signed_sa']:+.4f}"
        )

    def avg(xs):
        return sum(xs) / len(xs)

    print(
        f"  ==> 10-seed mean at 26b: L1/Sym={avg(ratios_sym):.3f} (min={min(ratios_sym):.3f}, max={max(ratios_sym):.3f}) | "
        f"L1/Rnd={avg(ratios_rnd):.3f} | Linf/Sym={avg(linf_ratios):.2f}x | "
        f"Top1%L2={avg(top1pcts):.2f}% | EffSup={avg(eff_supps):.2f}% | r(f,L_a)={avg(corrs):+.4f}"
    )


def audit_5_euler_variance_and_cayley_hitting():
    """
    Direct test of TWO key structural predictions:
      (5A) Euler-Product Variance Split: Delta === 1 (mod 8) (prime 2 splits -> higher V(alpha,B))
           vs Delta === 5 (mod 8) (prime 2 inert -> lower V(alpha,B)) across 20 balanced 26b semiprimes.
      (5B) Exact Cayley-Walk Hitting Error vs L^1-Fourier Bound & Expander Mixing Lemma on a 30b Cl(-N):
           Tests whether small-prime Cayley walks mu_t positively align with f_hat(S_B),
           making the true hit rate mu_t(S_B) > delta while the L^1 triangle bound STILL explodes!
    """
    print("\n" + "=" * 108)
    print("AUDIT 5: EULER-VARIANCE (1 mod 8 vs 5 mod 8) SPLIT & EXACT CAYLEY-WALK HITTING ERROR vs L^1 BOUND")
    print("=" * 108)

    # 5A: 20 balanced 26-bit semiprimes partitioned by Delta mod 8
    r_1m8, r_5m8 = [], []
    p_cur = next_prime(int(1.25 * (1 << 12)))
    q_cur = next_prime(int(1.65 * (1 << 12)))
    for i in range(20):
        p_cur = next_prime(p_cur + 2)
        q_cur = next_prime(q_cur + 6)
        N = p_cur * q_cur
        run = analyze_class_group_fourier(N, c_values=(0.5,), n_rand_trials=4, rng_seed=300 + i)
        res = run["results"][0.5]
        if (run["delta"] & 7) == 1:
            r_1m8.append((res["ratio_sym"], res["Linf_over_sym"], res["corr_signed_sa"]))
        else:
            r_5m8.append((res["ratio_sym"], res["Linf_over_sym"], res["corr_signed_sa"]))

    if r_1m8 and r_5m8:
        m1 = [sum(x[j] for x in r_1m8) / len(r_1m8) for j in range(3)]
        m5 = [sum(x[j] for x in r_5m8) / len(r_5m8) for j in range(3)]
        print(
            f"  [5A] 26b Split by Delta mod 8 (c=0.5): "
            f"Delta===1 mod 8 (p=2 splits, n={len(r_1m8):2d}): L1/Sym={m1[0]:.3f}, Linf/Sym={m1[1]:.2f}x, r={m1[2]:+.3f}"
        )
        print(
            f"                                         "
            f"Delta===5 mod 8 (p=2 inert,  n={len(r_5m8):2d}): L1/Sym={m5[0]:.3f}, Linf/Sym={m5[1]:.2f}x, r={m5[2]:+.3f}"
        )

    # 5B: Exact Cayley-walk hitting vs L^1-Fourier bound on 30-bit N (h = 7276, c = 0.5, B = 50)
    _, _, N30 = make_balanced_semiprime(30)
    k = 1 if ((-N30) & 3) == 1 else 3
    delta = -k * N30
    forms, prime_forms = enumerate_class_group(delta)
    h = len(forms)
    shape, _gens, coords = decompose_class_group(forms, delta)
    char_ords = compute_character_orders_grid(shape)
    nt = char_ords > 1

    B = 50
    sm_p = primes_up_to(B)
    ind = np.zeros(shape, dtype=np.float64)
    for f in forms:
        if is_B_smooth(f[0], sm_p):
            ind[coords[f]] = 1.0
    dens = float(np.mean(ind))
    f_hat = (np.fft.fftn(ind) / h).real

    # Symmetric Bach-generator Cayley step mu_1: uniform over {p_i, p_i^{-1}} for splitting primes <= B
    step_arr = np.zeros(shape, dtype=np.float64)
    n_gens = 0
    for p in sm_p:
        fp = prime_forms.get(p)
        if fp is not None:
            step_arr[coords[fp]] += 1.0
            step_arr[coords[qform_inverse(fp)]] += 1.0
            n_gens += 2
    step_arr /= n_gens
    # Fourier transform of 1-step transition kernel: mu_1_hat(psi) = E_{g ~ mu_1}[conj(psi(g))] (unnormalized by h!)
    mu1_hat = np.fft.fftn(step_arr).real
    lam_gap = float(np.max(np.abs(mu1_hat[nt])))

    print(f"\n  [5B] Exact Cayley-Walk Hitting Audit on 30-bit Cl({delta}) (h={h}, B={B}, deg={n_gens}, delta={dens:.4f}, spectral gap lambda={lam_gap:.4f}):")
    print(f"       {'steps t':>7s} | {'True mu_t(S_B)':>14s} | {'True |err|':>11s} | {'L1 Fourier Bnd':>14s} | {'EML (lam^t*L2*sqrt(h))':>22s} | {'L1/delta':>9s}")
    for t in (1, 2, 3, 4, 6, 8, 12, 16):
        mut_hat = mu1_hat ** t
        # Exact hitting probability via Parseval: mu_t(S_B) = sum_psi f_hat(psi) * mu_t_hat(psi)
        hit_prob = float(np.sum(f_hat * mut_hat))
        true_err = hit_prob - dens
        l1_bnd = float(np.sum(np.abs(f_hat[nt]) * np.abs(mut_hat[nt])))
        eml_bnd = (lam_gap ** t) * math.sqrt(dens * (1.0 - dens) * h)
        print(
            f"       {t:7d} | {hit_prob:14.6f} | {true_err:+11.6f} | {l1_bnd:14.6f} | {eml_bnd:22.6f} | {l1_bnd/dens:9.3f}"
        )


if __name__ == "__main__":
    audit_1_exact_enumeration_and_genus_checks()
    audit_2_fourier_spectrum_14b_to_30b()
    audit_4_multi_seed_26b()
    audit_5_euler_variance_and_cayley_hitting()
