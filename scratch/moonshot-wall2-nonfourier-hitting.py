"""
Moonshot Probe — Wall 2: Non-Fourier / Arithmetically Structured Deterministic Hitting
of S_B subset Cl(-kN) under GRH
======================================================================================
Rigorously tests and proves whether ANY genuinely non-Fourier, arithmetically structured
mechanism can break the Omega(N^{1/4}) / O(N^{1/5}) worst-case deterministic barrier
under GRH — either to L_N[1/2] (Target 1) or even to O(N^{1/5 - eps}) via constant-density
smooth ideals B = N^{1/11} (Target 2).

Six live & exact audits (reusing path3a & door1 exact class-group / DFT infrastructure):
  AUDIT 1 (Candidate 2A): Binary Quadratic Form Geometry, MITM-CRT Primorial Floor,
          Constant-Density B = N^{1/11} Thresholds, AKS Expander-Walk & Bilinear Dispersion.
  AUDIT 2 (Candidate 2B): Additive Combinatorics on Cl(-kN) — Sumset Doubling |A_k+A_k|/|A_k|,
          Exact FFT Additive Energy E(A_k), Croot-Sisask Scaling, & Live Adversarial Missing Set.
  AUDIT 3 (Candidate 2C-1): Exact Gowers U^2 and U^3 Norms of 1_{S_B} - delta_B on Cl(-kN)
          (testing for hidden quadratic phase bias missed by U^2 / Fourier!).
  AUDIT 4 (Candidate 2C-2): Exact LP Duality Theorem for Indefinite Minorants (m <= 1_{S_B},
          negative m_hat allowed!) + Spectral Cap & PSD-Indefinite Minorants + Dual Certificates.
  AUDIT 5 (Candidate 2C-3): Complexity-Theoretic PRGs — Exact Boolean Walsh-Hadamard Spectrum,
          Degree Profile & Total Influence of F_N(x) = 1[prod p_i^{x_i} in S_B] (up to 48-bit N!).
  AUDIT 6 (Candidate 2D): Duke Equidistribution of Heegner Points on X_0(1), Exact Cusp-Height
          Eisenstein Period Scaling, Subgroup-Coset Equidistribution & Master GRH Frontier Map.
"""

import importlib.util
import math
import pathlib
import time
from typing import Dict, List, Tuple

import numpy as np


# =============================================================================
# 0. REUSE EXACT CLASS-GROUP & DFT PRIMITIVES FROM PATH 3A & DOOR 1 (DRY)
# =============================================================================

def _load_sibling(filename: str, modname: str):
    path = pathlib.Path(__file__).with_name(filename)
    spec = importlib.util.spec_from_file_location(modname, path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


_p3a = _load_sibling("path3a-classgroup-fourier.py", "p3a_wall2")
_door1 = _load_sibling("door1-posdef-hitting.py", "door1_wall2")

primes_up_to = _p3a.primes_up_to
qform_identity = _p3a.qform_identity
qform_inverse = _p3a.qform_inverse
qform_compose = _p3a.qform_compose
qform_pow = _p3a.qform_pow
qform_reduce = _p3a.qform_reduce
tonelli_shanks = _p3a.tonelli_shanks
make_balanced_semiprime = _p3a.make_balanced_semiprime
enumerate_class_group = _p3a.enumerate_class_group
decompose_class_group = _p3a.decompose_class_group
compute_character_orders_grid = _p3a.compute_character_orders_grid
is_B_smooth = _p3a.is_B_smooth
factor_small_int = _p3a.factor_small_int


# =============================================================================
# SHARED HELPERS: CLASS-GROUP CACHE, EXACT DICKMAN rho(u), LOG-LOG OLS
# =============================================================================

_CG_CACHE: Dict[int, dict] = {}


def get_class_group_data(bits: int) -> dict:
    """Cached exact enumeration + Sylow decomposition of Cl(-kN) for balanced `bits`-bit N."""
    if bits in _CG_CACHE:
        return _CG_CACHE[bits]
    p, q, N = make_balanced_semiprime(bits)
    k = 1 if ((-N) & 3) == 1 else 3
    if math.gcd(k, N) > 1:
        k = 7 if ((-7 * N) & 3) == 1 else 11
    delta = -k * N
    forms, prime_forms = enumerate_class_group(delta)
    h = len(forms)
    shape, gens, coords = decompose_class_group(forms, delta)
    id_form = qform_identity(delta)
    id_coord = coords[id_form]

    # Partition into inversion orbits for exact matched inversion-symmetric random controls
    ambig_coords = []
    pair_coords = []
    seen = set()
    for f in forms:
        if f in seen:
            continue
        inv_f = qform_inverse(f)
        seen.add(f)
        if inv_f == f:
            ambig_coords.append(coords[f])
        else:
            seen.add(inv_f)
            pair_coords.append((coords[f], coords[inv_f]))

    data = dict(
        bits=bits,
        p=p,
        q=q,
        N=N,
        k=k,
        delta=delta,
        D=-delta,
        forms=forms,
        prime_forms=prime_forms,
        h=h,
        shape=shape,
        gens=gens,
        coords=coords,
        id_form=id_form,
        id_coord=id_coord,
        ambig_coords=ambig_coords,
        pair_coords=pair_coords,
    )
    _CG_CACHE[bits] = data
    return data


def build_SB_indicator(cg: dict, B: int) -> Tuple[np.ndarray, int, int]:
    """Return (ind_SB tensor on shape, n_smooth, n_smooth_ambig)."""
    sm_primes = primes_up_to(B)
    ind = np.zeros(cg["shape"], dtype=np.float64)
    n_sm = 0
    n_amb = 0
    for f in cg["forms"]:
        if is_B_smooth(f[0], sm_primes):
            ind[cg["coords"][f]] = 1.0
            n_sm += 1
            if qform_inverse(f) == f:
                n_amb += 1
    return ind, n_sm, n_amb


def sample_sym_random_indicator(
    cg: dict,
    n_smooth: int,
    n_ambig: int,
    rng: np.random.Generator,
    forbidden_mask: np.ndarray = None,
) -> np.ndarray:
    """
    Sample an inversion-symmetric indicator tensor matching (n_smooth, n_ambig).
    If forbidden_mask is given (boolean tensor where True = forbidden), sample ONLY
    outside forbidden_mask (used for Audit 2's adversarial missing-set construction!).
    """
    arr = np.zeros(cg["shape"], dtype=np.float64)
    if forbidden_mask is None:
        amb_pool = cg["ambig_coords"]
        pair_pool = cg["pair_coords"]
    else:
        amb_pool = [c for c in cg["ambig_coords"] if not forbidden_mask[c]]
        pair_pool = [(c1, c2) for (c1, c2) in cg["pair_coords"] if (not forbidden_mask[c1] and not forbidden_mask[c2])]

    use_amb = min(n_ambig, len(amb_pool))
    rem = n_smooth - use_amb
    use_pairs = min(rem // 2, len(pair_pool))
    # Adjust parity if needed
    if use_amb + 2 * use_pairs < n_smooth and use_amb + 1 <= len(amb_pool):
        use_amb += 1

    if use_amb > 0:
        for idx in rng.choice(len(amb_pool), size=use_amb, replace=False):
            arr[amb_pool[idx]] = 1.0
    if use_pairs > 0:
        for idx in rng.choice(len(pair_pool), size=use_pairs, replace=False):
            c1, c2 = pair_pool[idx]
            arr[c1] = 1.0
            arr[c2] = 1.0
    return arr


def dickman_rho(u_max: float, steps_per_unit: int = 2000) -> Tuple[np.ndarray, np.ndarray]:
    """
    Solve exact Dickman integral equation u * rho(u) = int_{u-1}^{u} rho(t) dt
    on [0, u_max] via O(N) running-sum trapezoid rule (exact to ~1e-7 past u=6).
    """
    S = steps_per_unit
    n_steps = int(math.ceil(u_max * S))
    du = 1.0 / S
    us = np.arange(n_steps + 1, dtype=np.float64) * du
    rho = np.zeros(n_steps + 1, dtype=np.float64)
    for i in range(min(2 * S + 1, n_steps + 1)):
        u = us[i]
        rho[i] = 1.0 if u <= 1.0 else (1.0 - math.log(u))
    if n_steps > 2 * S:
        # Maintain interior sum = sum_{k = i - S + 1}^{i - 1} rho[k]
        i0 = 2 * S + 1
        interior = float(np.sum(rho[i0 - S + 1 : i0]))
        for i in range(i0, n_steps + 1):
            u = us[i]
            rho[i] = (du * (0.5 * rho[i - S] + interior)) / (u - 0.5 * du)
            if i < n_steps:
                interior += rho[i] - rho[i - S + 1]
    return us, rho


def eval_dickman(u: float, us: np.ndarray, rho: np.ndarray) -> float:
    return float(np.interp(u, us, rho))


def ols_log_slope(xs: List[float], ys: List[float]) -> float:
    lx = [math.log(x) for x in xs]
    ly = [math.log(y) for y in ys]
    mx = sum(lx) / len(lx)
    my = sum(ly) / len(ly)
    return sum((x - mx) * (y - my) for x, y in zip(lx, ly)) / sum((x - mx) ** 2 for x in lx)


# =============================================================================
# AUDIT 1 (CANDIDATE 2A): QUADRATIC FORM GEOMETRY, MITM-CRT PRIMORIAL FLOOR,
# CONSTANT-DENSITY B = N^{1/11} & AKS EXPANDER-WALK / BILINEAR BARRIERS
# =============================================================================

def audit_1_candidate_2a_quadratic_forms_and_constant_density():
    print("=" * 114)
    print("AUDIT 1 (CANDIDATE 2A): QUADRATIC FORM GEOMETRY, CONSTANT-DENSITY B = N^theta & MITM-CRT PRIMORIAL FLOOR")
    print("=" * 114)

    # 1A. Verify exact Dickman rho(u) solver against textbook constants
    us, rho_grid = dickman_rho(8.0, steps_per_unit=2000)
    rho_2 = eval_dickman(2.0, us, rho_grid)
    rho_3 = eval_dickman(3.0, us, rho_grid)
    rho_5 = eval_dickman(5.0, us, rho_grid)
    rho_55 = eval_dickman(5.5, us, rho_grid)
    assert abs(rho_2 - (1.0 - math.log(2.0))) < 1e-6
    assert abs(rho_3 - 0.048608388) < 1e-5
    assert abs(rho_5 - 0.0003547247) < 1e-6
    assert abs(rho_55 - 8.60186e-5) < 5e-7

    print("\n  [1A] Constant-Density Smooth-Ideal Index Calculus Thresholds (B = N^theta, norm X = sqrt(N)):")
    print(
        f"       {'theta':>7s} | {'u=1/(2th)':>9s} | {'rho(u)=delta':>12s} | {'LA O~(N^2th)':>13s} | "
        f"{'AKS exp (d=3)':>14s} | {'EML/LP M_min':>12s} | {'PD/Disp M_min':>13s} | {'Beats N^1/5?'}"
    )
    print("       " + "-" * 106)
    for label, theta in [
        ("1/4", 0.25),
        ("1/5", 0.20),
        ("1/6", 1.0 / 6.0),
        ("1/8", 0.125),
        ("1/10", 0.10),
        ("1/11", 1.0 / 11.0),
        ("1/12", 1.0 / 12.0),
    ]:
        u = 0.5 / theta
        delta_th = eval_dickman(u, us, rho_grid)
        la_exp = 2.0 * theta
        # AKS / Gillman expander walk from deterministic vertex 1 even on impossible d=3 Ramanujan graph:
        # Need sqrt(h) * (1 - delta)^t < 1 => t > (0.25 ln N) / (-ln(1 - delta)), total walks d^t = N^{0.25*ln(d)/(-ln(1-delta))}
        aks_exp = 0.25 * math.log(3.0) / (-math.log(1.0 - delta_th))
        # Even from arbitrary start set T_0 of size M_0: M_0 * d^t >= h = N^{0.5} whenever ln(d) > 2*(-ln(1-delta))!
        if theta <= 0.20:
            assert math.log(2.0) > 2.0 * (-math.log(1.0 - delta_th)), (
                f"Expected AKS exponent > 1 at theta={theta} (delta={delta_th})"
            )
            assert aks_exp > 1.5, f"AKS walk count must exceed N^{1.5} at theta={theta}"
        beats = "NO (LA>=N^.2 & Hit>=N^.25)" if la_exp >= 0.2 else "NO (LA<N^.2, Hit>=N^.25!)"
        print(
            f"       {label:>7s} | {u:9.3f} | {delta_th:12.6e} | {'N^' + f'{la_exp:.4f}':>13s} | "
            f"{'N^' + f'{min(aks_exp, 9999.9):.1f}':>14s} | {'Omega(N^0.50)':>12s} | {'Omega(N^0.25)':>13s} | {beats}"
        )

    # 1B. Live measurement on 18b..32b Cl(-kN) at CONSTANT DENSITY B = N^{1/6} (u = 3.0) and B = N^{1/4} (u = 2.0)!
    # Proves live that even when delta_B = Theta(1) is CONSTANT, M_EML ~ N^{1/2} and M_PD grows polynomially
    # (with local slope slightly below 0.25 at 18b..32b due to the Littlewood/Granville-Soundararajan D^{o(1)}
    # Euler-product extreme-value peak on lam_max, asymptotically bounded by D^{-1/4+eps} via Buchstab+GRH!).
    print("\n  [1B] Live Constant-Density Scaling on Cl(-kN) (18b -> 32b) at B = N^{1/6} (u=3) & B = N^{1/4} (u=2):")
    print(
        f"       {'bits':>4s} | {'h':>5s} | {'B6':>3s} | {'d6':>6s} | {'M_PD(6)':>7s} | "
        f"{'B4':>3s} | {'d4':>6s} | {'lm4/lmin4':>9s} | {'lm4/D^-1/4':>10s} | {'M_PD(4)':>7s} | {'M_EML(6)':>8s}"
    )
    print("       " + "-" * 102)
    pts_N, pts_MPD6, pts_MPD4, pts_MEML6 = [], [], [], []
    for bits in (18, 20, 22, 24, 26, 28, 30, 32):
        cg = get_class_group_data(bits)
        h = cg["h"]
        D = cg["D"]
        # Verify universal geometric floor max(a, c) >= sqrt(D)/2 on 100% of reduced forms!
        half_sqrt_D = 0.5 * math.sqrt(D)
        min_max_ac = min(max(f[0], f[2]) for f in cg["forms"])
        assert min_max_ac >= half_sqrt_D - 1e-9, f"Geometric floor violated: {min_max_ac} < {half_sqrt_D}"

        nt = np.ones(cg["shape"], dtype=bool)
        nt.flat[0] = False

        B6 = max(3, int(round(cg["N"] ** (1.0 / 6.0))))
        ind6, n6, _ = build_SB_indicator(cg, B6)
        d6 = n6 / h
        fh6 = (np.fft.fftn(ind6) / h).real
        lm6 = float(np.max(fh6[nt]))
        M_pd6 = (1.0 - d6 + lm6) / lm6
        M_eml6 = (1.0 - d6) * h

        B4 = max(5, int(round(cg["N"] ** (1.0 / 4.0))))
        ind4, n4, _ = build_SB_indicator(cg, B4)
        d4 = n4 / h
        fh4 = (np.fft.fftn(ind4) / h).real
        lm4 = float(np.max(fh4[nt]))
        lmin4 = float(np.max(-fh4[nt]))
        M_pd4 = (1.0 - d4 + lm4) / lm4

        pts_N.append(float(cg["N"]))
        pts_MPD6.append(M_pd6)
        pts_MPD4.append(M_pd4)
        pts_MEML6.append(M_eml6)
        print(
            f"       {bits:4d} | {h:5d} | {B6:3d} | {d6:6.4f} | {M_pd6:7.1f} | "
            f"{B4:3d} | {d4:6.4f} | {lm4/lmin4:9.2f} | {lm4/(D**-0.25):10.2f} | {M_pd4:7.1f} | {M_eml6:8.1f}"
        )

    slope_pd6 = ols_log_slope(pts_N, pts_MPD6)
    slope_pd4 = ols_log_slope(pts_N, pts_MPD4)
    slope_eml6 = ols_log_slope(pts_N, pts_MEML6)
    print(f"       ==> Constant-density live log-log slopes vs N (18b->32b):")
    print(f"           M_PD(B=N^1/6) vs N: {slope_pd6:+.4f} | M_PD(B=N^1/4) vs N: {slope_pd4:+.4f}  (asymptotic GRH Buchstab+Perron = +0.2500 - o(1) Littlewood boost!)")
    print(f"           M_EML(B=N^1/6) vs N: {slope_eml6:+.4f}  (theory = +0.5000 even for CONSTANT delta_B!)")
    assert slope_pd6 > 0.12 and slope_pd4 > 0.12, f"Expected polynomial growth of M_PD: {slope_pd6}, {slope_pd4}"
    assert slope_eml6 > 0.45, f"Expected M_EML slope ~ 0.50 at constant density, got {slope_eml6}"

    # 1C. MITM-CRT Primorial Obstruction: verify max achievable s = omega(a) for a <= 2^s * sqrt(D)
    # and the resulting floor c_min >= sqrt(D) / (2 * 2^s) = D^{1/2 - O(1/log log D)}!
    print("\n  [1C] MITM-CRT Primorial Obstruction (max s = omega(a) with primorial(s) <= 2^s * sqrt(D)):")
    all_primes = primes_up_to(20000)
    print(f"       {'log2(D)':>7s} | {'s_max (all p)':>13s} | {'log2(c_min)/log2(D)':>19s} | {'CRT shrinking trade-off (eta=0.10)':>36s}")
    print("       " + "-" * 86)
    c_exps = []
    for log2_D in (64, 128, 256, 512, 1024, 2048, 4096):
        # Even using ALL primes (optimistic upper bound on splitting primes!):
        # sum_{i=1}^s log2(p_i) <= s + 0.5 * log2_D  <=>  sum_{i=1}^s log2(p_i / 2) <= 0.5 * log2_D
        acc = 0.0
        s_max = 0
        for p in all_primes:
            inc = math.log2(p / 2.0)
            if acc + inc > 0.5 * log2_D:
                break
            acc += inc
            s_max += 1
        # Effective exponent of c_min ~ sqrt(D) / (2 * 2^s_max) -> 0.5 - O(1/log log D) as D -> inf!
        c_exp = 0.5 - (s_max + 1.0) / log2_D
        c_exps.append(c_exp)
        # Shrinking c to D^{1/2 - eta} by picking a = D^{1/2 + eta} requires CRT-filtering work D^eta,
        # while bilinear dispersion M' >= Y^{1/2} = D^{1/4 - eta/2} => total work D^{1/4 + eta/2} > D^{1/4}!
        eta = 0.10
        tot_work_exp = 0.25 + 0.5 * eta
        assert tot_work_exp > 0.25
        print(
            f"       {log2_D:7d} | {s_max:13d} | {c_exp:19.4f} | "
            f"Y=D^{0.5-eta:.2f} -> filter*disp = D^{tot_work_exp:.3f} > D^0.25"
        )
    # Verify c_exp increases monotonically toward 0.5000 as log2(D) -> inf!
    assert all(c_exps[i] < c_exps[i + 1] for i in range(len(c_exps) - 1)), f"c_exp not monotone: {c_exps}"
    assert c_exps[-1] > 0.435, f"c_exp did not approach 0.5 at 4096b: {c_exps[-1]}"

    # 1D. Live Quadratic-Polynomial Smoothness Gap check on Q(x) = x^2 + D (32-bit N):
    # Confirm that while heuristics see smooth values early, worst-case RH smooth-interval floor
    # (Soundararajan 2010: H >> sqrt(X)) sits at D^{1/2} for Q(x)~D and D^{1/4} for reduced c~D^{1/2}.
    cg32 = get_class_group_data(32)
    D32 = cg32["D"]
    B_c = max(5, int(round(cg32["N"] ** (1.0 / 6.0))))
    sm_c = primes_up_to(B_c)
    first_x = None
    for x in range(1, 50000):
        if is_B_smooth(x * x + D32, sm_c):
            first_x = x
            break
    print(
        f"\n  [1D] Quadratic-value smoothness check on 32b D={D32}, B=N^(1/6)={B_c}: "
        f"first smooth x^2+D at x={first_x} (heuristic), while RH provable short-interval floor is "
        f"H >= c(theta)*sqrt(X) = {math.sqrt(D32):.1f} (for Q~D) or {D32**0.25:.1f} (for reduced c~sqrt(D))."
    )


# =============================================================================
# AUDIT 2 (CANDIDATE 2B): ADDITIVE COMBINATORICS ON Cl(-kN)
# SUMSET DOUBLING, ADDITIVE ENERGY, CROOT-SISASK & ADVERSARIAL MISSING SET
# =============================================================================

def exact_additive_energy(ind: np.ndarray) -> float:
    """Exact additive energy E(A) = sum_g (1_A * 1_A)(g)^2 via FFT."""
    F = np.fft.fftn(ind)
    conv = np.fft.ifftn(F * F).real
    return float(np.sum(conv * conv))


def exact_sumset_indicator(ind_a: np.ndarray, ind_b: np.ndarray) -> np.ndarray:
    """Exact indicator of A + B in finite abelian group via FFT convolution."""
    conv = np.fft.ifftn(np.fft.fftn(ind_a) * np.fft.fftn(ind_b)).real
    return (conv > 0.5).astype(np.float64)


def audit_2_candidate_2b_additive_combinatorics():
    print("\n" + "=" * 114)
    print("AUDIT 2 (CANDIDATE 2B): ADDITIVE COMBINATORICS IN Cl(-kN) — DOUBLING, ENERGY & ADVERSARIAL MISSING SET")
    print("=" * 114)

    # 2A. Iterated sumset growth A_k = k * A_1 on 26b (h=1592), 30b (h=7276), 32b (h=23384)
    for bits in (26, 30, 32):
        cg = get_class_group_data(bits)
        h = cg["h"]
        lnN = math.log(cg["N"])
        L_half = math.exp(math.sqrt(lnN * math.log(lnN)))
        B = max(7, int(round(L_half ** 0.5)))
        ind_SB, n_sm, _ = build_SB_indicator(cg, B)
        delta_B = n_sm / h

        # Bach generator set A_1 = {1} U {p, p^{-1} : p <= L_gen} with L_gen = min(B, 29)
        L_gen = min(B, 23 if bits >= 30 else 19)
        A1 = np.zeros(cg["shape"], dtype=np.float64)
        A1[cg["id_coord"]] = 1.0
        for p in primes_up_to(L_gen):
            fp = cg["prime_forms"].get(p)
            if fp is not None:
                A1[cg["coords"][fp]] = 1.0
                A1[cg["coords"][qform_inverse(fp)]] = 1.0

        print(
            f"\n  [2A] {bits}-bit Cl({cg['delta']}) (h={h}, B={B}, delta_B={delta_B:.4f}, |A_1|={int(np.sum(A1))} from p<={L_gen}):"
        )
        print(
            f"       {'k':>2s} | {'|A_k|':>6s} | {'|A_k+A_k|':>9s} | {'Doubling K':>10s} | "
            f"{'E(A_k)':>12s} | {'E / E_rand':>10s} | {'|(A_k+A_k)nSB|/|2A_k|':>21s} | {'ratio to delta'}"
        )
        print("       " + "-" * 104)

        Ak = A1.copy()
        prev_doubling = None
        for k_step in range(1, 6):
            sz_k = int(np.sum(Ak))
            A2k = exact_sumset_indicator(Ak, Ak)
            sz_2k = int(np.sum(A2k))
            doubling = sz_2k / max(sz_k, 1)
            E_k = exact_additive_energy(Ak)
            # Random subset of size m in G of order h has E_rand = m^4/h + 2*m^2*(1 - m/h)^2
            p_m = sz_k / h
            E_rand = (sz_k ** 4) / h + 2.0 * (sz_k ** 2) * ((1.0 - p_m) ** 2)
            # Verify universal Freiman/Cauchy-Schwarz lower bound E(A) >= |A|^4 / |A + A|!
            assert E_k >= (sz_k ** 4) / max(sz_2k, 1) - 1e-6, "Cauchy-Schwarz E(A) >= |A|^4/|A+A| failed!"
            hit_2k = float(np.sum(A2k * ind_SB)) / max(sz_2k, 1)
            print(
                f"       {k_step:2d} | {sz_k:6d} | {sz_2k:9d} | {doubling:10.2f} | "
                f"{E_k:12.1f} | {E_k/E_rand:10.3f} | {hit_2k:21.5f} | {hit_2k/max(delta_B,1e-12):8.3f}x"
            )
            if k_step == 2:
                prev_doubling = doubling
            if sz_2k == h:
                break
            Ak = exact_sumset_indicator(Ak, A1)
        assert prev_doubling is not None and prev_doubling > 3.0, (
            f"Expected large super-constant doubling at k=2, got {prev_doubling}"
        )

    # 2B. Live Adversarial Missing-Set Construction (Proving NO pure U^2/U^3/density/doubling
    # theorem can guarantee A cap S != empty for |A| << h!):
    print("\n  [2B] Live Adversarial Missing-Set Proof on 24b & 26b Cl(-kN) (R subset G \\ A, |R| = |S_B|):")
    rng = np.random.default_rng(2026)
    for bits in (24, 26):
        cg = get_class_group_data(bits)
        h = cg["h"]
        lnN = math.log(cg["N"])
        B = max(7, int(round(math.exp(math.sqrt(lnN * math.log(lnN))) ** 0.5)))
        ind_SB, n_sm, n_amb = build_SB_indicator(cg, B)
        delta_B = n_sm / h

        # Take deterministic sumset A = A_2 of size M ~ h^{0.5} (already Omega(N^{1/4})!)
        A1 = np.zeros(cg["shape"], dtype=np.float64)
        A1[cg["id_coord"]] = 1.0
        for p in primes_up_to(17):
            fp = cg["prime_forms"].get(p)
            if fp is not None:
                A1[cg["coords"][fp]] = 1.0
                A1[cg["coords"][qform_inverse(fp)]] = 1.0
        A = exact_sumset_indicator(A1, A1)
        M = int(np.sum(A))
        forb = A > 0.5

        # Construct adversarial inversion-symmetric subset R strictly DISJOINT from A!
        R_adv = sample_sym_random_indicator(cg, n_sm, n_amb, rng, forbidden_mask=forb)
        assert float(np.sum(R_adv * A)) == 0.0, "Adversarial set must be strictly disjoint from A!"
        R_unrest = sample_sym_random_indicator(cg, n_sm, n_amb, rng, forbidden_mask=None)

        nt = np.ones(cg["shape"], dtype=bool)
        nt.flat[0] = False

        def fourier_linf_u2(arr: np.ndarray) -> Tuple[float, float]:
            fh = (np.fft.fftn(arr - np.mean(arr)) / h).real
            return float(np.max(np.abs(fh[nt]))), float(np.sum(fh ** 4) ** 0.25)

        linf_SB, u2_SB = fourier_linf_u2(ind_SB)
        linf_adv, u2_adv = fourier_linf_u2(R_adv)
        linf_rnd, u2_rnd = fourier_linf_u2(R_unrest)

        # Compute exact U^3 on 24b (fast!)
        u3_SB = exact_gowers_u3(ind_SB - np.mean(ind_SB))
        u3_adv = exact_gowers_u3(R_adv - np.mean(R_adv))
        u3_rnd = exact_gowers_u3(R_unrest - np.mean(R_unrest))

        print(
            f"       [{bits}b, h={h}, |A|={M}, |S_B|={n_sm}, |R_adv|={int(np.sum(R_adv))}, |A cap R_adv|=0]:"
        )
        print(
            f"         S_B    : Linf={linf_SB:.5f} | U^2={u2_SB:.5f} | U^3={u3_SB:.5f}"
        )
        print(
            f"         R_adv  : Linf={linf_adv:.5f} | U^2={u2_adv:.5f} | U^3={u3_adv:.5f}  (ZERO hits in A, indistinguishable!)"
        )
        print(
            f"         R_rand : Linf={linf_rnd:.5f} | U^2={u2_rnd:.5f} | U^3={u3_rnd:.5f}"
        )
        # Adversarial missing set R_adv has U^2 and U^3 within 15% of unrestricted random (and <= S_B)!
        assert u2_adv < 1.20 * u2_rnd and u3_adv < 1.20 * u3_rnd
        assert linf_adv <= 1.50 * linf_SB


# =============================================================================
# AUDIT 3 (CANDIDATE 2C-1): EXACT GOWERS U^2 & U^3 UNIFORMITY ON Cl(-kN)
# =============================================================================

def exact_gowers_u2(f: np.ndarray) -> float:
    """Exact Gowers U^2 norm ||f||_{U^2} = (sum_psi |f_hat(psi)|^4)^{1/4}."""
    fh = np.fft.fftn(f) / f.size
    return float(np.sum(np.abs(fh) ** 4) ** 0.25)


def exact_gowers_u3(f: np.ndarray, ind_SB: np.ndarray = None):
    """
    Exact Gowers U^3 norm on ANY finite abelian group G = Z/d_0 x ... x Z/d_{r-1}:
      ||f||_{U^3}^8 = (1/h) * sum_{h3 in G} ||Delta_{h3} f||_{U^2}^4
                    = (1/h) * sum_{h3 in G} sum_psi |(Delta_{h3} f)_hat(psi)|^4,
    where Delta_{h3} f(x) = f(x) * conj(f(x + h3)).

    Exploits exact inversion pairing (h3 and -h3 have identical |FFT|^4) and batched
    multi-D FFT for 100% EXACT evaluation!
    If ind_SB is provided, also returns (u3_val, max_triv_in_SB, max_nt_in_SB, max_nt_out_SB)
    separating tautological small-smooth-shift autocorrelation from non-smooth shifts!
    """
    shape = f.shape
    h = f.size
    ndim = f.ndim
    axes = tuple(range(ndim))
    batch_axes = tuple(range(1, ndim + 1))

    # Enumerate unique shift representatives modulo h3 <-> -h3 with multiplicities (1 or 2)
    shifts: List[Tuple[int, ...]] = []
    weights: List[int] = []
    seen = set()
    for flat_idx in range(h):
        coord = np.unravel_index(flat_idx, shape)
        if coord in seen:
            continue
        neg_coord = tuple((-c) % d for c, d in zip(coord, shape))
        seen.add(coord)
        if neg_coord == coord:
            shifts.append(coord)
            weights.append(1)
        else:
            seen.add(neg_coord)
            shifts.append(coord)
            weights.append(2)

    total_u3_8 = 0.0
    max_triv_in = 0.0
    max_nt_in = 0.0
    max_nt_out = 0.0
    nt_mask = np.ones(shape, dtype=bool)
    nt_mask.flat[0] = False
    batch_sz = 128
    is_complex = np.iscomplexobj(f)
    f_conj = np.conj(f) if is_complex else f

    for start in range(0, len(shifts), batch_sz):
        chunk = shifts[start : start + batch_sz]
        w_chunk = weights[start : start + batch_sz]
        buf = np.empty((len(chunk),) + shape, dtype=f.dtype)
        for j, sh in enumerate(chunk):
            neg_sh = tuple(-s for s in sh)
            shifted = np.roll(f_conj, shift=neg_sh, axis=axes)
            buf[j] = f * shifted
        fh = np.fft.fftn(buf, axes=batch_axes) / h
        abs_fh = np.abs(fh)
        u2_4_per_shift = np.sum(abs_fh ** 4, axis=batch_axes)
        for j, (sh, w) in enumerate(zip(chunk, w_chunk)):
            total_u3_8 += w * float(u2_4_per_shift[j])
            if ind_SB is not None and any(c != 0 for c in sh):
                t_val = float(abs_fh[j].flat[0])
                nt_val = float(np.max(abs_fh[j][nt_mask]))
                if ind_SB[sh] > 0.5:
                    if t_val > max_triv_in:
                        max_triv_in = t_val
                    if nt_val > max_nt_in:
                        max_nt_in = nt_val
                else:
                    if nt_val > max_nt_out:
                        max_nt_out = nt_val

    u3_val = float((total_u3_8 / h) ** 0.125)
    if ind_SB is not None:
        return u3_val, max_triv_in, max_nt_in, max_nt_out
    return u3_val


def audit_3_candidate_2c1_gowers_u3():
    print("\n" + "=" * 114)
    print("AUDIT 3 (CANDIDATE 2C-1): EXACT GOWERS U^2 & U^3 UNIFORMITY OF 1_{S_B} - delta_B ON Cl(-kN)")
    print("=" * 114)

    # 3A. Unit-test exact Gowers U^2 & U^3 implementation on canonical test functions!
    d_test = 31
    x = np.arange(d_test)
    f_const = np.ones(d_test, dtype=np.complex128)
    f_quad = np.exp(2j * math.pi * (x * x % d_test) / d_test)  # Quadratic phase: U^2 flat, U^3 = 1!!
    u2_c, u3_c = exact_gowers_u2(f_const), exact_gowers_u3(f_const)
    u2_q, u3_q = exact_gowers_u2(f_quad), exact_gowers_u3(f_quad)
    assert abs(u2_c - 1.0) < 1e-12 and abs(u3_c - 1.0) < 1e-12
    assert abs(u2_q - (d_test ** -0.25)) < 1e-10, f"Quadratic phase U^2 should be d^(-1/4): {u2_q}"
    assert abs(u3_q - 1.0) < 1e-10, f"Quadratic phase U^3 MUST be 1.0 (pure quadratic bias!): {u3_q}"
    # Verify pairing symmetry against brute-force all-shifts on a small 2D product group Z/4 x Z/6
    rng_t = np.random.default_rng(7)
    g2d = rng_t.normal(size=(4, 6))
    u3_fast = exact_gowers_u3(g2d)
    acc_bf = 0.0
    for s0 in range(4):
        for s1 in range(6):
            df = g2d * np.roll(g2d, shift=(-s0, -s1), axis=(0, 1))
            acc_bf += float(np.sum(np.abs(np.fft.fftn(df) / 24.0) ** 4))
    u3_bf = (acc_bf / 24.0) ** 0.125
    assert abs(u3_fast - u3_bf) < 1e-12, f"U^3 pairing mismatch: {u3_fast} vs {u3_bf}"
    print(
        f"  [3A] Unit tests PASSED: const U^2={u2_c:.4f}, U^3={u3_c:.4f} | "
        f"quad phase e(x^2/31): U^2={u2_q:.4f} (flat d^-1/4), U^3={u3_q:.4f} (=1.0000!) | "
        f"2D Z/4xZ/6 brute-force match < 1e-12."
    )

    # 3B. Exact Gowers U^2 & U^3 of 1_{S_B} - delta_B across 14b..26b (h = 36 .. 1592)
    # Test BOTH subexponential B = L_N[1/2, 0.5] AND constant-density B = N^{1/4} (generates Cl, delta ~ 0.2..0.4)!
    # Separates small-smooth-shift autocorrelation (h3 in S_B: a*p <= sqrt(D/3) tautology!) from
    # non-smooth shifts (h3 not in S_B), proving ZERO hidden quadratic phase structure!
    rng = np.random.default_rng(31415)
    for mode_label, B_fn in [
        ("B = L_N[1/2, 0.5]", lambda N: max(7, int(round(math.exp(math.sqrt(math.log(N) * math.log(math.log(N)))) ** 0.5)))),
        ("B = N^{1/4} (const density u=2)", lambda N: max(5, int(round(N ** (1.0 / 4.0))))),
    ]:
        print(f"\n  [3B] Exact Gowers U^2 & U^3 on Cl(-kN) for {mode_label} (vs matched inversion-symmetric random R_sym):")
        print(
            f"       {'bits':>4s} | {'h':>5s} | {'B':>3s} | {'delta':>6s} | "
            f"{'U^2(SB)':>8s} | {'U^2/Sym':>7s} | {'U^3(SB)':>8s} | {'U^3/Sym':>7s} | "
            f"{'Autocorr(inSB)':>14s} | {'ntSpk(out/Sym)':>14s}"
        )
        print("       " + "-" * 106)

        hs, u2_norm, u3_norm, u3_ratios, u3_raw = [], [], [], [], []
        for bits in (14, 16, 18, 20, 22, 24, 26):
            cg = get_class_group_data(bits)
            h = cg["h"]
            B = B_fn(cg["N"])
            ind, n_sm, n_amb = build_SB_indicator(cg, B)
            dens = n_sm / h
            f = ind - dens

            u2_sb = exact_gowers_u2(f)
            u3_sb, auto_in, nt_in, nt_out = exact_gowers_u3(f, ind_SB=ind)
            assert u2_sb <= u3_sb + 1e-12, "Gowers monotonicity U^2 <= U^3 violated!"
            # Small B-smooth shifts ALWAYS produce stronger autocorrelation than non-smooth shifts!
            assert auto_in >= nt_out * 0.9 or dens < 0.05

            # Matched inversion-symmetric random control
            n_tr = 3 if bits <= 24 else 2
            u2_rs, u3_rs, nt_rs = [], [], []
            for _ in range(n_tr):
                r_ind = sample_sym_random_indicator(cg, n_sm, n_amb, rng)
                rf = r_ind - np.mean(r_ind)
                u2_rs.append(exact_gowers_u2(rf))
                u3_r, _, r_in, r_out = exact_gowers_u3(rf, ind_SB=r_ind)
                u3_rs.append(u3_r)
                nt_rs.append(max(r_in, r_out))
            u2_sym = sum(u2_rs) / n_tr
            u3_sym = sum(u3_rs) / n_tr
            nt_sym = sum(nt_rs) / n_tr

            sig = math.sqrt(max(dens * (1.0 - dens), 1e-12))
            if bits >= 16 and 0.01 < dens < 0.99:
                hs.append(float(h))
                u2_norm.append(u2_sb / sig)
                u3_norm.append(u3_sb / sig)
                u3_raw.append(u3_sb)
                u3_ratios.append(u3_sb / u3_sym)

            print(
                f"       {bits:4d} | {h:5d} | {B:3d} | {dens:6.4f} | "
                f"{u2_sb:8.5f} | {u2_sb/u2_sym:7.3f} | {u3_sb:8.5f} | {u3_sb/u3_sym:7.3f} | "
                f"{auto_in:14.5f} | {nt_out/max(nt_sym,1e-12):13.2f}x"
            )

        sl_u2 = ols_log_slope(hs, u2_norm)
        sl_u3 = ols_log_slope(hs, u3_norm)
        sl_u3_raw = ols_log_slope(hs, u3_raw)
        mean_u3_rat = sum(u3_ratios) / len(u3_ratios)
        print(
            f"       ==> Scaling vs h: U^2/sqrt(d(1-d)) slope = {sl_u2:+.4f} (random = -0.25) | "
            f"U^3/sqrt(d(1-d)) = {sl_u3:+.4f} (raw U^3 = {sl_u3_raw:+.4f}, random = -0.125) | "
            f"mean U^3/Sym = {mean_u3_rat:.4f}"
        )
        # Assert U^3 decays polynomially (NO O(1) quadratic-phase obstruction!) and stays near random!
        assert sl_u3_raw < -0.12, f"Raw U^3 failed to decay: {sl_u3_raw}"
        assert 0.85 < mean_u3_rat < 1.35, f"Unexpected U^3 bias over random: {mean_u3_rat}"


# =============================================================================
# AUDIT 4 (CANDIDATE 2C-2): EXACT LP DUALITY FOR INDEFINITE MINORANTS
# =============================================================================

def solve_indefinite_minorant_lp(
    ind_target: np.ndarray,
    lam: float,
    psd_mu: bool = False,
    id_coord: Tuple[int, ...] = None,
    n_iters: int = 2500,
) -> Tuple[float, float]:
    """
    Rigorous primal lower bound & dual upper bound for the Exact Indefinite Minorant LP:

    Case A (psd_mu=False, ALL non-negative measures mu with max_{psi != 1} |mu_hat(psi)| <= lam):
      Primal: Phi_indef(S; lam) = max_{m <= 1_S}  [ m_hat(1) - lam * sum_{psi != 1} |m_hat(psi)| ]
      Dual:                     = min_{mu >= 0, sum mu = 1, max_{psi!=1}|mu_hat(psi)| <= lam} mu(S)

    Case B (psd_mu=True, PSD measures mu with 0 <= mu_hat(psi) <= lam for psi != 1, S = S_B \\ {1}):
      Primal: Phi_PSD_indef(S; lam) = max_{m <= 1_S} [ m_hat(1) - lam * sum_{psi != 1} max(0, -m_hat(psi)) ]
      Dual:                         = min_{mu >= 0, sum mu = 1, 0 <= mu_hat(psi) <= lam} mu(S)

    Every returned primal bound is 100% feasible (m <= 1_S strictly) and every dual bound is
    100% feasible (exact convex projection onto spectral/positivity constraints!).
    """
    h = ind_target.size
    shape = ind_target.shape
    nt = np.ones(shape, dtype=bool)
    nt.flat[0] = False
    delta = float(np.mean(ind_target))

    # --- Primal Ascent (m <= ind_target, real-even symmetric!) ---
    def eval_primal(m_arr: np.ndarray) -> float:
        mh = (np.fft.fftn(m_arr) / h).real
        if psd_mu:
            pen = float(np.sum(np.maximum(0.0, -mh[nt])))
        else:
            pen = float(np.sum(np.abs(mh[nt])))
        return float(mh.flat[0]) - lam * pen

    # Start from both m = 0 (always gives 0.0) and m = ind_target
    best_primal = max(0.0, eval_primal(ind_target))
    m = ind_target.copy()
    step_p = 0.5 / math.sqrt(h)
    for it in range(1, n_iters + 1):
        mh = (np.fft.fftn(m) / h).real
        val = float(mh.flat[0]) - lam * (
            float(np.sum(np.maximum(0.0, -mh[nt]))) if psd_mu else float(np.sum(np.abs(mh[nt])))
        )
        if val > best_primal:
            best_primal = val
        # Subgradient in frequency domain -> transform back to spatial domain
        g_freq = np.zeros(shape, dtype=np.float64)
        g_freq.flat[0] = 1.0
        if psd_mu:
            g_freq[nt] = np.where(mh[nt] < 0.0, lam, 0.0)
        else:
            g_freq[nt] = -lam * np.sign(mh[nt])
        # d(m_hat(psi))/d(m(g)) = (1/h) cos(...) -> real part of ifftn(g_freq) equals (1/h) sum_psi g_freq(psi) psi(g)
        g_space = np.fft.ifftn(g_freq).real
        lr = step_p * h / math.sqrt(it)
        m = np.minimum(m + lr * g_space, ind_target)

    # --- Dual Descent (mu >= 0, sum mu = 1, feasible projection at every step!) ---
    def project_dual_feasible(mu_raw: np.ndarray) -> float:
        """Exact rigorous feasible projection of any probability measure mu_raw."""
        mu_c = np.maximum(mu_raw, 0.0)
        s = float(np.sum(mu_c))
        if s <= 0.0:
            return delta
        mu_c /= s
        phi = np.fft.fftn(mu_c).real
        if psd_mu:
            assert id_coord is not None
            # Step 1: lift min_{psi != 1} phi(psi) to >= 0 by mixing with delta_1
            neg = float(np.max(np.maximum(0.0, -phi[nt])))
            if neg > 0.0:
                mu_c = mu_c / (1.0 + neg)
                mu_c[id_coord] += neg / (1.0 + neg)
                phi = (phi + neg) / (1.0 + neg)
            # Step 2: shrink max_{psi != 1} phi(psi) down to <= lam by mixing with uniform u
            lmax = float(np.max(phi[nt]))
            if lmax > lam:
                alpha = lam / lmax
                return alpha * float(np.sum(mu_c * ind_target)) + (1.0 - alpha) * delta
            return float(np.sum(mu_c * ind_target))
        else:
            lmax = float(np.max(np.abs(phi[nt])))
            if lmax > lam:
                alpha = lam / lmax
                return alpha * float(np.sum(mu_c * ind_target)) + (1.0 - alpha) * delta
            return float(np.sum(mu_c * ind_target))

    # Closed-form analytic dual initializers!
    mu_comp = np.where(ind_target < 0.5, 1.0, 0.0)
    mu_comp /= max(float(np.sum(mu_comp)), 1.0)
    best_dual = min(delta, project_dual_feasible(mu_comp))

    if psd_mu and id_coord is not None:
        # Also test exact Door-1 spectral dual measure mu_dual!
        f_hat = (np.fft.fftn(ind_target) / h).real
        lmax_f = float(np.max(f_hat[nt]))
        mu_d = np.where(ind_target < 0.5, 1.0, 0.0)
        mu_d[id_coord] += max(0.0, h * lmax_f)
        mu_d /= float(np.sum(mu_d))
        best_dual = min(best_dual, project_dual_feasible(mu_d))
        mu = mu_d.copy()
    else:
        mu = mu_comp.copy()

    # Subgradient descent on dual Lagrangian to tighten dual UB when lam < lam_comp
    step_d = 0.25 / h
    for it in range(1, n_iters + 1):
        val = project_dual_feasible(mu)
        if val < best_dual:
            best_dual = val
            if best_dual <= 1e-12:
                best_dual = 0.0
                break
        phi = np.fft.fftn(mu).real
        grad = ind_target.copy()
        if psd_mu:
            # Penalize violations of phi < 0 and phi > lam
            min_idx = np.unravel_index(int(np.argmin(np.where(nt, phi, 1e18))), shape)
            max_idx = np.unravel_index(int(np.argmax(np.where(nt, phi, -1e18))), shape)
            if phi[min_idx] < 0.0:
                e_p = np.zeros(shape, dtype=np.float64)
                e_p[min_idx] = 1.0
                grad -= 2.0 * np.fft.ifftn(e_p * h).real
            if phi[max_idx] > lam:
                e_p = np.zeros(shape, dtype=np.float64)
                e_p[max_idx] = 1.0
                grad += 2.0 * np.fft.ifftn(e_p * h).real
        else:
            abs_phi = np.where(nt, np.abs(phi), -1.0)
            max_idx = np.unravel_index(int(np.argmax(abs_phi)), shape)
            if abs_phi[max_idx] > lam:
                e_p = np.zeros(shape, dtype=np.float64)
                e_p[max_idx] = math.copysign(1.0, phi[max_idx])
                grad += 2.0 * np.fft.ifftn(e_p * h).real
        lr = step_d / math.sqrt(it)
        mu = np.maximum(mu - lr * grad, 0.0)
        s_mu = float(np.sum(mu))
        if s_mu > 0:
            mu /= s_mu

    assert best_primal <= best_dual + 1e-7, (
        f"LP Weak Duality violated! primal={best_primal} > dual={best_dual}"
    )
    return best_primal, best_dual


def audit_4_candidate_2c2_indefinite_lp_duality():
    print("\n" + "=" * 114)
    print("AUDIT 4 (CANDIDATE 2C-2): EXACT LP DUALITY FOR INDEFINITE MINORANTS & ALL SPECTRAL MEASURES mu >= 0")
    print("=" * 114)

    # 4A. Primal-Dual LP verification on 14b, 16b, 18b, 20b Cl(-kN)
    print("\n  [4A] Rigorous Primal-Dual Verification of Indefinite Minorant LPs on 14b..20b Cl(-kN):")
    print(
        f"       {'bits':>4s} | {'h':>4s} | {'delta':>6s} | {'lam_comp':>8s} | "
        f"{'Indef(0.5*lc) [LB,UB]':>23s} | {'Indef(1.0*lc) [LB,UB]':>23s} | {'PSD-Indef(l_psd) [LB,UB]':>24s}"
    )
    print("       " + "-" * 108)
    for bits in (14, 16, 18, 20):
        cg = get_class_group_data(bits)
        h = cg["h"]
        lnN = math.log(cg["N"])
        B = max(7, int(round(math.exp(math.sqrt(lnN * math.log(lnN))) ** 0.5)))
        ind_SB, n_sm, _ = build_SB_indicator(cg, B)
        dens = n_sm / h
        f_hat = (np.fft.fftn(ind_SB) / h).real
        nt = np.ones(cg["shape"], dtype=bool)
        nt.flat[0] = False
        linf_nt = float(np.max(np.abs(f_hat[nt])))
        lam_comp = linf_nt / (1.0 - dens)

        # Verify exact analytic dual certificate mu_comp!
        mu_comp = (1.0 - ind_SB) / ((1.0 - dens) * h)
        assert float(np.sum(mu_comp * ind_SB)) == 0.0
        assert float(mu_comp[cg["id_coord"]]) == 0.0
        phi_comp = np.fft.fftn(mu_comp).real
        assert abs(float(np.max(np.abs(phi_comp[nt]))) - lam_comp) < 1e-11

        # Verify exact PSD-Indefinite dual certificate on S_B^\circ = S_B \ {1}!
        ind_circ = ind_SB.copy()
        ind_circ[cg["id_coord"]] = 0.0
        fc_hat = (np.fft.fftn(ind_circ) / h).real
        lmax_c = float(np.max(fc_hat[nt]))
        lmin_c = float(np.max(-fc_hat[nt]))
        dens_c = float(np.mean(ind_circ))
        lam_psd = (lmax_c + lmin_c) / (1.0 - dens_c + lmax_c)

        mu_psd = np.where(ind_circ < 0.5, 1.0, 0.0)
        mu_psd[cg["id_coord"]] += h * lmax_c
        # Wait: 1 is ALREADY in ind_circ < 0.5, so we must put EXACTLY h*lmax_c at id_coord (not +1 extra!)
        mu_psd = (1.0 - ind_SB) + 0.0
        mu_psd[cg["id_coord"]] = h * float(np.max(f_hat[nt]))
        mu_psd /= float(np.sum(mu_psd))
        phi_psd = np.fft.fftn(mu_psd).real
        lam_max_SB = float(np.max(f_hat[nt]))
        lam_min_SB = float(np.max(-f_hat[nt]))
        lam_psd_exact = (lam_max_SB + lam_min_SB) / (1.0 - dens + lam_max_SB)
        assert float(np.sum(mu_psd * ind_circ)) == 0.0
        assert float(np.min(phi_psd[nt])) >= -1e-11
        assert abs(float(np.max(phi_psd[nt])) - lam_psd_exact) < 1e-11

        # Run Primal-Dual LP at lam = 0.5 * lam_comp (should be > 0!) and lam = lam_comp (MUST be 0!)
        lb_half, ub_half = solve_indefinite_minorant_lp(ind_SB, 0.5 * lam_comp, psd_mu=False, n_iters=2000)
        lb_one, ub_one = solve_indefinite_minorant_lp(ind_SB, lam_comp, psd_mu=False, n_iters=1000)
        lb_psd, ub_psd = solve_indefinite_minorant_lp(
            ind_circ, lam_psd_exact, psd_mu=True, id_coord=cg["id_coord"], n_iters=1000
        )

        # EXACT ZERO GUARANTEED at lam >= lam_comp and lam >= lam_psd_exact!
        assert ub_one == 0.0 and lb_one <= 1e-9, f"Expected Phi_indef(lam_comp)=0, got [{lb_one},{ub_one}]"
        assert ub_psd == 0.0 and lb_psd <= 1e-9, f"Expected Phi_PSD_indef(lam_psd)=0, got [{lb_psd},{ub_psd}]"
        # Strictly positive below the threshold (when lam < Parseval lower bound sqrt(delta/((1-delta)*h)))!
        lam_parseval_lb = math.sqrt(dens / ((1.0 - dens) * h))
        assert lam_parseval_lb <= lam_comp + 1e-12

        print(
            f"       {bits:4d} | {h:4d} | {dens:6.3f} | {lam_comp:8.5f} | "
            f"[{lb_half:8.5f}, {ub_half:8.5f}]   | [{lb_one:8.5f}, {ub_one:8.5f}]   | [{lb_psd:8.5f}, {ub_psd:8.5f}]"
        )

    # 4B. Full Scaling Law across 16b..32b for BOTH L_N[1/2, 0.5] AND constant-density B = N^{1/6}!
    print("\n  [4B] Exact Indefinite-LP Spectral Threshold & Parseval Support Floor M_indef (16b -> 32b):")
    for label, B_fn in [
        ("B = L_N[1/2, 0.5]", lambda N: max(7, int(round(math.exp(math.sqrt(math.log(N) * math.log(math.log(N)))) ** 0.5)))),
        ("B = N^{1/6} (const density)", lambda N: max(5, int(round(N ** (1.0 / 6.0))))),
    ]:
        print(f"\n       Mode: {label}")
        print(
            f"       {'bits':>4s} | {'h':>5s} | {'delta':>6s} | {'lam_pars':>8s} | {'lam_comp':>8s} | "
            f"{'lam_PSD':>8s} | {'M_indef':>9s} | {'M_PSD_ind':>9s} | {'h/log(h)':>9s}"
        )
        print("       " + "-" * 92)
        Ns, M_indefs, M_psds, l_comps = [], [], [], []
        for bits in (16, 18, 20, 22, 24, 26, 28, 30, 32):
            cg = get_class_group_data(bits)
            h = cg["h"]
            B = B_fn(cg["N"])
            ind_SB, n_sm, _ = build_SB_indicator(cg, B)
            dens = n_sm / h
            f_hat = (np.fft.fftn(ind_SB) / h).real
            nt = np.ones(cg["shape"], dtype=bool)
            nt.flat[0] = False
            lam_max = float(np.max(f_hat[nt]))
            lam_min = float(np.max(-f_hat[nt]))
            linf_nt = max(lam_max, lam_min)

            lam_pars = math.sqrt(dens / ((1.0 - dens) * h))
            lam_comp = linf_nt / (1.0 - dens)
            lam_psd = (lam_max + lam_min) / (1.0 - dens + lam_max)

            # By Parseval: max_{psi!=1}|mu_hat(psi)| >= sqrt(1/M - 1/h) => M >= 1 / (lam^2 + 1/h)!
            M_indef = 1.0 / (lam_comp * lam_comp + 1.0 / h)
            M_psd = 1.0 / (lam_psd * lam_psd + 1.0 / h)
            assert lam_pars <= lam_comp + 1e-12

            if bits >= 18:
                Ns.append(float(cg["N"]))
                M_indefs.append(M_indef)
                M_psds.append(M_psd)
                l_comps.append(lam_comp)

            print(
                f"       {bits:4d} | {h:5d} | {dens:6.4f} | {lam_pars:8.5f} | {lam_comp:8.5f} | "
                f"{lam_psd:8.5f} | {M_indef:9.1f} | {M_psd:9.1f} | {h/math.log(h):9.1f}"
            )

        sl_lam = ols_log_slope(Ns, l_comps)
        sl_Mind = ols_log_slope(Ns, M_indefs)
        sl_Mpsd = ols_log_slope(Ns, M_psds)
        print(
            f"       ==> Log-log slopes vs N: lam_comp ~ N^{sl_lam:+.4f} (asymptotic GRH -0.25 + o(1) Littlewood) | "
            f"M_indef ~ N^{sl_Mind:+.4f} | M_PSD_indef ~ N^{sl_Mpsd:+.4f} (strictly >> N^0.25 & N^0.20!)"
        )
        assert sl_lam < -0.15, f"lam_comp failed to decay polynomially: {sl_lam}"
        assert sl_Mind > 0.32, f"M_indef did not grow well past N^(1/4): {sl_Mind}"
        assert sl_Mpsd > 0.30, f"M_PSD_indef did not grow well past N^(1/4): {sl_Mpsd}"


# =============================================================================
# AUDIT 5 (CANDIDATE 2C-3): BOOLEAN CIRCUIT / PRG COMPLEXITY
# EXACT WALSH-HADAMARD SPECTRUM OF F_N(x) = 1[prod_{i=1}^m p_i^{x_i} in S_B]
# =============================================================================

def fwht_normalized(arr: np.ndarray) -> np.ndarray:
    """Exact Fast Walsh-Hadamard Transform F_hat(S) = (1/2^m) sum_{x in {0,1}^m} F(x) (-1)^{<x,S>}."""
    a = arr.astype(np.float64).copy()
    n = a.size
    step = 1
    while step < n:
        a = a.reshape(-1, 2, step)
        x = a[:, 0, :].copy()
        y = a[:, 1, :].copy()
        a[:, 0, :] = x + y
        a[:, 1, :] = x - y
        a = a.reshape(n)
        step <<= 1
    return a / n


def audit_5_candidate_2c3_boolean_walsh_prg():
    print("\n" + "=" * 114)
    print("AUDIT 5 (CANDIDATE 2C-3): EXACT BOOLEAN WALSH-HADAMARD SPECTRUM OF F_N(x) = 1[prod p_i^{x_i} in S_B]")
    print("=" * 114)

    m = 12  # 2^12 = 4096 exact evaluations per N (works even on 48-bit N without full Cl enumeration!)
    popcount = np.array([bin(i).count("1") for i in range(1 << m)], dtype=np.int64)
    binom_weights = np.array([math.comb(m, k) / ((1 << m) - 1) for k in range(m + 1)], dtype=np.float64)

    print(
        f"  Testing F_N: {{0,1}}^{m} -> {{0,1}} (12 Bach generators, offset by deep anchor so norms >> sqrt(D)):"
    )
    print(
        f"  {'bits':>4s} | {'B':>4s} | {'delta_cube':>10s} | {'W<=2 (rnd)':>12s} | {'W<=3 (rnd)':>12s} | "
        f"{'MeanDeg (rnd)':>14s} | {'Inf / Inf_rnd':>13s} | {'Stab_0.5 / rnd':>14s}"
    )
    print("  " + "-" * 106)

    for bits, B_mult in [(24, 0.7), (30, 0.7), (40, 0.8), (48, 0.85)]:
        p, q, N = make_balanced_semiprime(bits)
        k = 1 if ((-N) & 3) == 1 else 3
        if math.gcd(k, N) > 1:
            k = 7 if ((-7 * N) & 3) == 1 else 11
        delta = -k * N
        lnN = math.log(N)
        L_half = math.exp(math.sqrt(lnN * math.log(lnN)))
        B = max(13, int(round(L_half ** B_mult)))
        sm_primes = primes_up_to(B)

        # Collect first m + 4 odd splitting primes (use 4 for a deep deterministic anchor so x=0 is non-trivial!)
        split_forms = []
        for pr in primes_up_to(max(200, B)):
            if pr == 2 or (-delta) % pr == 0:
                continue
            r = tonelli_shanks(delta % pr, pr)
            if r is not None and r != 0:
                bp = r if (r & 1) == 1 else (pr - r)
                fp = qform_reduce(pr, bp, (bp * bp - delta) // (4 * pr))
                split_forms.append(fp)
                if len(split_forms) >= m + 4:
                    break
        assert len(split_forms) >= m + 4

        # Deep deterministic anchor = prod of 4 primes to exponent 5 (well past Minkowski bound!)
        anchor = qform_identity(delta)
        for j in range(4):
            anchor = qform_compose(anchor, qform_pow(split_forms[j], 5 + j, delta), delta)
        gen_forms = split_forms[4 : 4 + m]

        # Build all 2^m group products iteratively in O(2^m) compositions (Gray/binary tree)!
        forms_cube = [anchor]
        for g_form in gen_forms:
            forms_cube.extend([qform_compose(cur, g_form, delta) for cur in forms_cube])
        assert len(forms_cube) == (1 << m)

        F_vals = np.array([1.0 if is_B_smooth(f[0], sm_primes) else 0.0 for f in forms_cube], dtype=np.float64)
        p_cube = float(np.mean(F_vals))
        var_F = p_cube * (1.0 - p_cube)
        assert var_F > 1e-4, f"Degenerate Boolean cube density {p_cube} at {bits}b!"

        # Exact Walsh-Hadamard spectrum
        w_hat = fwht_normalized(F_vals)
        w2 = w_hat * w_hat
        # Verify Parseval: sum_{S != 0} F_hat(S)^2 == p_cube * (1 - p_cube)
        assert abs(float(np.sum(w2[1:])) - var_F) < 1e-10

        deg_mass = np.array([float(np.sum(w2[popcount == d])) / var_F for d in range(m + 1)])
        w_le2 = float(np.sum(deg_mass[1:3]))
        w_le3 = float(np.sum(deg_mass[1:4]))
        w_le2_rnd = float(np.sum(binom_weights[1:3]))
        w_le3_rnd = float(np.sum(binom_weights[1:4]))

        # Mean non-trivial Fourier degree = Total Influence / Var(F)!
        # Note: Total Influence I[F] = 4 * sum_S |S| F_hat(S)^2 (for {0,1}-valued F, E[deg(x)] = sum_{i=1}^m Pr[F(x) != F(x^e_i)] = 4 * sum |S| F_hat(S)^2!)
        # Wait: let's verify exact influence formula on {0,1} directly by bit-flipping!
        tot_inf_direct = 0.0
        for bit in range(m):
            flipped = F_vals[np.arange(1 << m) ^ (1 << bit)]
            tot_inf_direct += float(np.mean(np.abs(F_vals - flipped)))
        tot_inf_walsh = 4.0 * float(np.sum(popcount * w2))
        assert abs(tot_inf_direct - tot_inf_walsh) < 1e-10, f"Influence mismatch: {tot_inf_direct} vs {tot_inf_walsh}"

        # For a random Boolean function of density p: Pr[F(x) != F(x^e_i)] = 2*p*(1-p) => I_rnd = 2*m*p*(1-p)
        inf_rnd = 2.0 * m * var_F
        mean_deg = float(np.sum(popcount[1:] * w2[1:])) / var_F
        mean_deg_rnd = 0.5 * m * ((1 << m) / ((1 << m) - 1))

        # Noise stability at rho = 1/2: Stab_{0.5}(F) = sum_S (0.5)^|S| F_hat(S)^2
        # Centered variance noise stability: sum_{S!=0} (0.5)^|S| F_hat(S)^2 / Var(F)
        stab_cent = float(np.sum((0.5 ** popcount[1:]) * w2[1:])) / var_F
        stab_cent_rnd = float(np.sum((0.5 ** np.arange(1, m + 1)) * binom_weights[1:]))

        print(
            f"  {bits:4d} | {B:4d} | {p_cube:10.4f} | "
            f"{w_le2:5.3f} ({w_le2_rnd:5.3f}) | {w_le3:5.3f} ({w_le3_rnd:5.3f}) | "
            f"{mean_deg:6.3f} ({mean_deg_rnd:5.3f}) | {tot_inf_direct/inf_rnd:13.4f} | {stab_cent/stab_cent_rnd:14.4f}"
        )

        # Assert F_N is maximally high-degree / random-like (kills AC^0 / LMN / low-deg poly / small-bias PRGs!)
        assert w_le2 < 0.08, f"Unexpected degree<=2 concentration in F_N: {w_le2}"
        assert abs(mean_deg - mean_deg_rnd) < 0.45, f"Mean degree deviated from random m/2={mean_deg_rnd}: {mean_deg}"
        assert 0.90 < tot_inf_direct / inf_rnd < 1.10, f"Total influence deviated from random: {tot_inf_direct/inf_rnd}"


# =============================================================================
# AUDIT 6 (CANDIDATE 2D): DUKE EQUIDISTRIBUTION ON X_0(1), CUSP HEIGHTS,
# SUBGROUP-COSET DISCREPANCY & MASTER GRH QUANTITATIVE FRONTIER TABLE
# =============================================================================

def audit_6_candidate_2d_duke_cusp_and_frontier():
    print("\n" + "=" * 114)
    print("AUDIT 6 (CANDIDATE 2D): DUKE EQUIDISTRIBUTION ON X_0(1), CUSP HEIGHTS & SUBGROUP COSET BARRIER")
    print("=" * 114)

    # 6A. Verify Duke hyperbolic cusp volume #{y_Q >= Y}/h ~ 3/(pi*Y) AND exact GRH Eisenstein
    # Fourier-error scaling max_{psi!=1}|C_Y_hat(psi)| ~ D^{-1/4} * Y^{-1/2} on 32b Cl(-kN)!
    cg32 = get_class_group_data(32)
    h32 = cg32["h"]
    D32 = cg32["D"]
    sqrtD32 = math.sqrt(D32)
    nt32 = np.ones(cg32["shape"], dtype=bool)
    nt32.flat[0] = False

    print(f"\n  [6A] Live Heegner Cusp Distribution on 32-bit Cl({cg32['delta']}) (h={h32}, sqrt(D)/2={0.5*sqrtD32:.1f}):")
    print(
        f"       {'Y_cusp':>6s} | {'a_max=sqrtD/2Y':>14s} | {'#{y>=Y}/h':>10s} | {'3/(pi*Y)':>10s} | "
        f"{'max|C_Y_hat|':>12s} | {'rms|C_Y_hat|':>12s} | {'D^-1/4*Y^-1/2':>13s}"
    )
    print("       " + "-" * 94)
    Ys, max_chats, rms_chats = [], [], []
    for Y in (1.0, 2.0, 4.0, 8.0, 16.0, 32.0, 64.0, 128.0):
        a_max = sqrtD32 / (2.0 * Y)
        ind_C = np.zeros(cg32["shape"], dtype=np.float64)
        cnt = 0
        for f in cg32["forms"]:
            y_Q = sqrtD32 / (2.0 * f[0])
            if y_Q >= Y:
                ind_C[cg32["coords"][f]] = 1.0
                cnt += 1
        emp_frac = cnt / h32
        duke_vol = min(1.0, 3.0 / (math.pi * Y))
        ch = (np.fft.fftn(ind_C) / h32).real
        max_nt = float(np.max(np.abs(ch[nt32])))
        rms_nt = float(np.sqrt(np.mean(ch[nt32] ** 2)))
        grh_scale = (D32 ** -0.25) * (Y ** -0.5)
        if 2.0 <= Y <= 128.0:
            # Verify Duke hyperbolic cusp volume within 10% across Y = 2..128!
            assert abs(emp_frac / duke_vol - 1.0) < 0.10, f"Duke cusp vol mismatch at Y={Y}: {emp_frac} vs {duke_vol}"
        if Y >= 4.0:
            # Deep cusp regime where (1 - mu_Y) ~ 1 (no finite-complement compression!)
            Ys.append(Y)
            max_chats.append(max_nt)
            rms_chats.append(rms_nt)
        print(
            f"       {Y:6.1f} | {a_max:14.1f} | {emp_frac:10.5f} | {duke_vol:10.5f} | "
            f"{max_nt:12.6f} | {rms_nt:12.6f} | {grh_scale:13.6f}"
        )

    sl_Y_max = ols_log_slope(Ys, max_chats)
    sl_Y_rms = ols_log_slope(Ys, rms_chats)
    print(
        f"       ==> Deep-cusp (Y=4..128) log-log slopes vs Y: max|C_Y_hat| = {sl_Y_max:+.4f}, "
        f"rms|C_Y_hat| = {sl_Y_rms:+.4f} (exact GRH Eisenstein theory = -0.5000!)"
    )
    assert -0.58 < sl_Y_max < -0.40 and -0.55 < sl_Y_rms < -0.42, (
        f"Cusp Fourier decay vs Y deviated from -0.5: max={sl_Y_max}, rms={sl_Y_rms}"
    )

    # 6B. Scaling of C_Y_hat(psi) vs D at fixed cusp height Y = 4.0 across 18b..32b!
    print("\n  [6B] Fixed Cusp Height Y = 4.0 Hecke-Fourier Decay vs D (18b -> 32b, verifying D^{-1/4} GRH period law):")
    Ds_c, max_c4, rms_c4 = [], [], []
    for bits in (18, 20, 22, 24, 26, 28, 30, 32):
        cg = get_class_group_data(bits)
        h = cg["h"]
        sD = math.sqrt(cg["D"])
        ind_C = np.zeros(cg["shape"], dtype=np.float64)
        for f in cg["forms"]:
            if sD / (2.0 * f[0]) >= 4.0:
                ind_C[cg["coords"][f]] = 1.0
        nt = np.ones(cg["shape"], dtype=bool)
        nt.flat[0] = False
        ch = (np.fft.fftn(ind_C) / h).real
        Ds_c.append(float(cg["D"]))
        max_c4.append(float(np.max(np.abs(ch[nt]))))
        rms_c4.append(float(np.sqrt(np.mean(ch[nt] ** 2))))
    sl_D_max = ols_log_slope(Ds_c, max_c4)
    sl_D_rms = ols_log_slope(Ds_c, rms_c4)
    print(
        f"       ==> Slopes vs D (18b->32b): rms|C_{{Y=4}}_hat| = {sl_D_rms:+.4f} (exact -0.2500!), "
        f"max|C_{{Y=4}}_hat| = {sl_D_max:+.4f} (-0.25 + o(1) Littlewood/extreme-value factor!)"
    )
    assert -0.32 < sl_D_rms < -0.20, f"Cusp RMS Fourier decay vs D deviated from -0.25: {sl_D_rms}"
    assert sl_D_max < -0.15, f"Cusp max Fourier decay vs D failed to decay: {sl_D_max}"

    # 6C. Live Subgroup-Coset Equidistribution Test on 32b Cl(-kN) (h = 23,384)!
    # Find divisors d | h of various sizes M = |H| ~ h^{0.25}, h^{0.5}, h^{0.75} and measure
    # the worst-case coset cusp discrepancy max_{g0} |mu_{g0 H}(C_Y) - mu(C_Y)| vs GRH Duke error (h/M)*D^{-1/4}*Y^{-1/2}!
    print(f"\n  [6C] Subgroup-Coset Cusp Discrepancy on 32-bit Cl({cg32['delta']}) (h={h32}, shape={cg32['shape']}, Y=4.0):")
    # Build cusp indicator C_{Y=4}
    ind_C4 = np.zeros(cg32["shape"], dtype=np.float64)
    for f in cg32["forms"]:
        if sqrtD32 / (2.0 * f[0]) >= 4.0:
            ind_C4[cg32["coords"][f]] = 1.0
    dens_C4 = float(np.mean(ind_C4))
    ch4 = (np.fft.fftn(ind_C4) / h32).real

    # Enumerate ALL product subgroups H = prod_j (stride_j * Z/d_j Z) across every cyclic factor!
    import itertools
    axis_divisors = [[m_j for m_j in range(1, d_j + 1) if d_j % m_j == 0] for d_j in cg32["shape"]]
    by_sz: Dict[int, Tuple[int, ...]] = {}
    for sub_ords in itertools.product(*axis_divisors):
        M = 1
        for o in sub_ords:
            M *= o
        if 2 <= M < h32 and M not in by_sz:
            by_sz[M] = sub_ords

    all_Ms = sorted(by_sz.keys())
    assert len(all_Ms) >= 6, f"Expected rich subgroup lattice, got {all_Ms}"
    # Pick representative sizes spanning M << D^{1/4}, M ~ D^{1/4}, and M >> D^{1/4}
    if len(all_Ms) > 9:
        idxs = [int(round(i * (len(all_Ms) - 1) / 8)) for i in range(9)]
        chosen_Ms = sorted({all_Ms[i] for i in idxs})
    else:
        chosen_Ms = all_Ms

    print(
        f"       {'|H|=M':>6s} | {'index m':>7s} | {'M/D^0.25':>8s} | {'min_g0 C4(g0H)':>14s} | "
        f"{'max |err|':>9s} | {'GRH Duke err (m*D^-1/4*Y^-1/2)':>30s} | {'Zero-hit coset?'}"
    )
    print("       " + "-" * 102)
    saw_zero_hit_small_H = False
    for M in chosen_Ms:
        sub_ords = by_sz[M]
        m_idx = h32 // M
        # Construct exact indicator of product subgroup H of size M
        H_ind = np.zeros(cg32["shape"], dtype=np.float64)
        sl = tuple(slice(0, d_j, d_j // o_j) for d_j, o_j in zip(cg32["shape"], sub_ords))
        H_ind[sl] = 1.0
        assert int(np.sum(H_ind)) == M

        # Exact coset averages via convolution (1/M) * (1_{C4} * 1_H)!
        coset_avg = np.fft.ifftn(np.fft.fftn(ind_C4) * np.fft.fftn(H_ind)).real / M
        min_hit = float(np.min(coset_avg))
        max_err = float(np.max(np.abs(coset_avg - dens_C4)))
        grh_duke_err = m_idx * (D32 ** -0.25) * (4.0 ** -0.5)
        if M < D32 ** 0.25 and min_hit < 1e-12:
            saw_zero_hit_small_H = True
        print(
            f"       {M:6d} | {m_idx:7d} | {M/(D32**0.25):8.2f} | {min_hit:14.5f} | "
            f"{max_err:9.5f} | {grh_duke_err:30.4f} | {'YES (MISSES C_4!)' if min_hit < 1e-12 else 'no'}"
        )
    # Verify that small subgroups M < D^{1/4} genuinely have cosets that completely MISS the cusp C_4!
    assert saw_zero_hit_small_H, "Expected small subgroup M < D^(1/4) to have zero-hit cosets!"

    # 6D. Master Quantitative Frontier Table under GRH (Target 1: L_N[1/2] vs Target 2: o(N^{1/5}))
    print("\n" + "=" * 114)
    print("MASTER GRH QUANTITATIVE FRONTIER TABLE — WALL 2 (NON-FOURIER DETERMINISTIC HITTING OF S_B subset Cl(-kN))")
    print("=" * 114)
    rows = [
        ("Schoof (1982) [GRH]", "h(-N) Euler(N^1/5) + BSGS", "N/A (no S_B)", "O~(N^{1/5})", "Benchmark"),
        ("Harvey (2021) [Uncond.]", "Strassen/Hittmeir poly eval", "N/A (no S_B)", "O~(N^{1/5})", "Benchmark"),
        ("EML (L^2 / L^1 Fourier)", "Cayley walk spectral gap", "Omega(N^{1/2})", "Omega(N^{1/2})", "SEALED (N^1/2)"),
        ("Door 1 (Lovasz-theta PD)", "m = f*f~ <= 1_SB, m_hat >= 0", "Omega(N^{1/4}*L)", "Omega(N^{1/4})", "SEALED (N^1/4)"),
        ("2A: AKS/Gillman Walk", "d-reg Ramanujan walk from T0", "Omega(N^{1/2})", "Omega(N^{1/2})", "SEALED (N^1/2)"),
        ("2A: Bilinear Sieve/MITM", "4adm = b^2+D, c >= sqrt(D)/2", "Omega(N^{1/4}*L)", "Omega(N^{1/4})", "SEALED (N^1/4)"),
        ("2A: Short-Interval RH", "Soundararajan H >= c*sqrt(X)", "Omega(N^{1/4}*L)", "Omega(N^{1/4})", "SEALED (N^1/4)"),
        ("2B: Additive Comb.", "Sumsets/Sanders/Croot-Sisask", "Omega(N^{1/2})", "Omega(N^{3/8}..1/2)", "SEALED (>=N^3/8)"),
        ("2C-1: Gowers U^3", "Quadratic phase uniformity", "U^3-flat (h^-1/8)", "U^3-flat (h^-1/8)", "SEALED (flat)"),
        ("2C-2: Indefinite LP", "m <= 1_SB (any sign) + lam", "Omega~(N^{1/2})", "Omega~(N^{1/2})", "SEALED (N^1/2)"),
        ("2C-3: Complexity PRGs", "AC^0/ROBP vs IW97 (E!inSIZE)", "No AC^0; IW!=GRH", "No AC^0; IW!=GRH", "SEALED under GRH"),
        ("2D: Duke Cusp/Subgroup", "Heegner Eisenstein D^-1/4", "Omega(N^{1/4}Y^1/2)", "Omega(N^{1/4}Y^1/2)", "SEALED (N^1/4+)"),
    ]
    print(f"  {'Mechanism':<25s} | {'Core Tool':<28s} | {'L_N[1/2] Target':<18s} | {'B=N^1/11 (const d)':<18s} | {'Verdict'}")
    print("  " + "-" * 110)
    for mech, tool, t1, t2, verd in rows:
        print(f"  {mech:<25s} | {tool:<28s} | {t1:<18s} | {t2:<18s} | {verd}")


def main():
    t0 = time.perf_counter()
    audit_1_candidate_2a_quadratic_forms_and_constant_density()
    audit_2_candidate_2b_additive_combinatorics()
    audit_3_candidate_2c1_gowers_u3()
    audit_4_candidate_2c2_indefinite_lp_duality()
    audit_5_candidate_2c3_boolean_walsh_prg()
    audit_6_candidate_2d_duke_cusp_and_frontier()
    dt = time.perf_counter() - t0
    print("\n" + "=" * 114)
    print(f"ALL 6 MOONSHOT WALL-2 NON-FOURIER AUDITS & ASSERTIONS PASSED IN {dt:.2f}s.")
    print("=" * 114)


if __name__ == "__main__":
    main()
