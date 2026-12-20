#!/usr/bin/env python3
"""
Second-Round Adversarial Referee Verification Script for Paper #2:
  paper/almost_all_deterministic_class_group_structure.tex

Tests all quantitative edge cases of the Round-1 patches and independently
reproduces every subtle defect / edge case uncovered in Round 2.
Must exit 0 with all assertions passing.
"""

import math
import cmath
import re
import time
from fractions import Fraction
import numpy as np


def sieve_primes(n: int) -> list[int]:
    if n < 2:
        return []
    is_p = bytearray(b"\x01") * (n + 1)
    is_p[0] = is_p[1] = 0
    for i in range(2, int(n**0.5) + 1):
        if is_p[i]:
            is_p[i * i : n + 1 : i] = b"\x00" * ((n - i * i) // i + 1)
    return [i for i, v in enumerate(is_p) if v]


def kronecker_symbol(a: int, n: int) -> int:
    if n == 0:
        return 1 if abs(a) == 1 else 0
    if n == 1:
        return 1
    if n == 2:
        if a % 2 == 0:
            return 0
        r = a % 8
        return 1 if r in (1, 7) else -1
    if n < 0:
        return (-1 if a < 0 else 1) * kronecker_symbol(a, -n)
    # Odd prime or composite n > 2 via Jacobi
    res = 1
    while n % 2 == 0:
        res *= kronecker_symbol(a, 2)
        n //= 2
    if n == 1:
        return res
    a %= n
    while a != 0:
        while a % 2 == 0:
            a //= 2
            if n % 8 in (3, 5):
                res = -res
        a, n = n, a
        if a % 4 == 3 and n % 4 == 3:
            res = -res
        a %= n
    return res if n == 1 else 0


def L_scale(ln_X: float, c: float) -> float:
    return math.exp(c * math.sqrt(ln_X * math.log(ln_X)))


def ln_L_scale(ln_X: float, c: float) -> float:
    return c * math.sqrt(ln_X * math.log(ln_X))


# ============================================================================
# TEST 1: F1 — Zero-Sum Filter & Independent-Row Concentration Audit
# ============================================================================
def test_1_f1_adversary_and_concentration():
    print("=" * 78)
    print("TEST 1 (F1): Zero-Sum Filter & Independent-Row Smooth-Relation Model")
    print("=" * 78)

    # 1A. Verify exact local Fourier factors under BOTH models:
    # Model A (line 871): P(v_p = e) proportional to p^{-e*alpha} (e >= 0)
    # Model B (split-prime, matching line 877): P(v_p = 0) prop 1, P(v_p = e) prop 2*p^{-e*alpha} (e >= 1)
    B = 200
    primes = sieve_primes(B)
    alpha = 0.85

    for q in [2, 3, 5, 7]:
        a = 1
        cos_val = math.cos(2 * math.pi * a / q)
        assert 1.0 - cos_val >= 2.0 / (q * q) - 1e-12

        prod_A = 1.0
        prod_B = 1.0
        sum_p_alpha = 0.0
        for p in primes:
            ep = int(math.floor(math.log(B) / math.log(p)))
            # Exact Model A expectation of e(a * tau * v / q)
            ZA = sum(p ** (-e * alpha) for e in range(ep + 1))
            numA = 1.0 + sum(math.cos(2 * math.pi * a * e / q) * (p ** (-e * alpha)) for e in range(1, ep + 1))
            phiA = numA / ZA
            assert abs(phiA) <= 1.0 + 1e-12

            # Exact Model B expectation (factor 2 for split primes e >= 1)
            ZB = 1.0 + 2.0 * sum(p ** (-e * alpha) for e in range(1, ep + 1))
            numB = 1.0 + 2.0 * sum(math.cos(2 * math.pi * a * e / q) * (p ** (-e * alpha)) for e in range(1, ep + 1))
            phiB = numB / ZB
            assert abs(phiB) <= 1.0 + 1e-12

            if p >= 11:
                # Confirm Model A matches 1 - (1 - cos)*p^{-alpha} + O(p^{-2alpha})
                predA = (1.0 + cos_val * p ** (-alpha)) / (1.0 + p ** (-alpha))
                assert abs(phiA - predA) < 5.0 * (p ** (-2 * alpha))
                # Confirm Model B matches line 877: (1 + 2*cos*p^{-alpha})/(1 + 2*p^{-alpha})
                predB = (1.0 + 2.0 * cos_val * p ** (-alpha)) / (1.0 + 2.0 * p ** (-alpha))
                assert abs(phiB - predB) < 8.0 * (p ** (-2 * alpha))
                # Confirm Model A and Model B differ by a factor of 2 in the p^{-alpha} coefficient!
                if q == 2:
                    # Model A: 1 - 2*p^{-alpha} (matches line 875); Model B: 1 - 4*p^{-alpha} (matches line 877)
                    assert abs((1.0 - phiA) / (p ** (-alpha)) - 2.0) < 0.6
                    assert abs((1.0 - phiB) / (p ** (-alpha)) - 4.0) < 1.2

            prod_A *= phiA
            prod_B *= phiB
            sum_p_alpha += p ** (-alpha)

        # Notice at p=2, q=2, Model B has negative local factor (2*2^{-alpha} > 1), still |phiB| <= 1
        assert abs(prod_A) < math.exp(-0.5 * (2.0 / (q * q)) * sum_p_alpha)
        assert abs(prod_B) < math.exp(-0.5 * (4.0 / (q * q)) * sum_p_alpha)
        print(f"  1A. q={q}: |prod_A|={abs(prod_A):.3e}, |prod_B|={abs(prod_B):.3e}, sum p^-a={sum_p_alpha:.2f} [OK]")

    # 1B. Verify the F1 Concentration Bug: E[||H_off||_F^2] ~ M^2 / (q * R)
    # Show numerically that when R = c*M (small multiple of M), ||H_off||_F and ||Delta_C_off||_F
    # scale as sqrt(M^2 / (q*R)) >> 1, whereas when R >> M^2 / eps^2 they vanish!
    rng = np.random.default_rng(20261220)
    G_primes = sieve_primes(500)[2:]  # primes 5..499 (M = 93)
    M = len(G_primes)
    alpha_sim = 0.80
    q_filter = 3

    # Exact Model A probabilities per prime
    probs_v = []
    wp_list = []
    ev2_list = []
    ev4_list = []
    for p in G_primes:
        ep = int(math.floor(math.log(500) / math.log(p)))
        weights = np.array([p ** (-e * alpha_sim) for e in range(ep + 1)], dtype=float)
        probs = weights / weights.sum()
        ev2 = float(np.sum((np.arange(ep + 1) ** 2) * probs))
        ev4 = float(np.sum((np.arange(ep + 1) ** 4) * probs))
        probs_v.append(probs)
        wp_list.append(ev2)  # exact variance normalization
        ev2_list.append(ev2)
        ev4_list.append(ev4)
    wp_arr = np.array(wp_list)
    inv_sqrt_w = 1.0 / np.sqrt(wp_arr)

    def simulate_frobenius(R_rows: int):
        # Generate R_rows independent rows in Model A
        V = np.zeros((R_rows, M), dtype=np.int16)
        for j, probs in enumerate(probs_v):
            u = rng.random(R_rows)
            cdf = np.cumsum(probs)
            V[:, j] = np.searchsorted(cdf, u)
        signs = rng.choice(np.array([-1, 1], dtype=np.int16), size=(R_rows, M))
        R_mat = V * signs
        # Zero-sum filter mod q_filter
        mask = (np.sum(R_mat, axis=1) % q_filter) == 0
        Rf = R_mat[mask].astype(float)
        Vf2 = (V[mask].astype(float)) ** 2
        row_frac = Rf.shape[0] / R_rows

        # Normalized Gram matrix (normalized by R_rows / q_filter)
        Z = Rf * inv_sqrt_w[None, :]
        H_norm = (Z.T @ Z) / (R_rows / q_filter)
        H_off = H_norm - np.diag(np.diag(H_norm))
        frob_H_off = float(np.linalg.norm(H_off, "fro"))

        # Normalized co-occurrence C_tilde (normalized by R_rows / q_filter)
        Y = Vf2 * inv_sqrt_w[None, :]
        C_norm = (Y.T @ Y) / (R_rows / q_filter)
        C_model = np.outer(np.sqrt(wp_arr), np.sqrt(wp_arr))
        Delta_C = C_norm - C_model
        np.fill_diagonal(Delta_C, 0.0)
        frob_C_off = float(np.linalg.norm(Delta_C, "fro"))
        min_eig = float(np.linalg.eigvalsh(H_norm)[0])
        return row_frac, frob_H_off, frob_C_off, min_eig

    # At R = 5*M (scaling ~ M): ||H_off||_F^2 ~ q * M^2 / R = q*M/5 >> 1!
    rf_small, fH_small, fC_small, mineig_small = simulate_frobenius(5 * M)
    # Theoretical prediction for E[||H_off||_F^2] under R/q normalization:
    # Var((H_norm)_{ij}) = (q / R) * E[v_i^2]E[v_j^2]/(w_i w_j) = q / R => E[||H_off||_F^2] = q * M(M-1) / R
    pred_fH_small = math.sqrt(q_filter * M * (M - 1) / (5 * M))
    assert abs(fH_small / pred_fH_small - 1.0) < 0.25
    assert fH_small > 5.0 and fC_small > 5.0  # DIVERGES (> 5, completely violates <= eta_X << 1!)

    # Exact theoretical row fraction via discrete Fourier expansion over Z/qZ
    exact_row_frac = 1.0 / q_filter
    for a_mode in range(1, q_filter):
        prod_mode = 1.0
        for p, probs in zip(G_primes, probs_v):
            phi_p = probs[0] + sum(math.cos(2 * math.pi * a_mode * e / q_filter) * probs[e] for e in range(1, len(probs)))
            prod_mode *= phi_p
        exact_row_frac += prod_mode / q_filter

    # At R = 500*M (~ 5*M^2): Frobenius shrinks by factor 10!
    rf_large, fH_large, fC_large, mineig_large = simulate_frobenius(500 * M)
    pred_fH_large = math.sqrt(q_filter * M * (M - 1) / (500 * M))
    assert abs(fH_large / pred_fH_large - 1.0) < 0.20
    assert abs(rf_large - exact_row_frac) < 0.01
    assert mineig_large > 0.3
    print(f"  1B. M={M}, q={q_filter}:")
    print(f"      R=  5*M ({5*M:5d}): ||H_off||_F={fH_small:.2f} (pred {pred_fH_small:.2f}), ||Delta_C||_F={fC_small:.2f}, min_eig={mineig_small:.2f} [E2/E5 FAIL!]")
    print(f"      R=500*M ({500*M:5d}): ||H_off||_F={fH_large:.2f} (pred {pred_fH_large:.2f}), ||Delta_C||_F={fC_large:.2f}, min_eig={mineig_large:.2f} [shrinks as sqrt(M^2/R)]")

    # 1C. Asymptotic check: R_harv = L_X[1/2, 5] >> M^3 * eta_X^{-2} = L_X[1/2, 1.5 + o(1)],
    # whereas M * (ln X)^{10} << M^2 (violates Frobenius concentration asymptotically!).
    for bits in [256, 512, 1024, 2048, 8192, 16384]:
        ln_X = bits * math.log(2.0)
        ln_M = ln_L_scale(ln_X, 0.5) - math.log(2.0 * ln_L_scale(ln_X, 0.5))
        ln_R_claimed = ln_M + 10.0 * math.log(ln_X)
        ln_R_actual = ln_L_scale(ln_X, 5.0)
        # eta_X = exp(-c * sqrt(ln X) / (ln ln X)^{5/2}); take generous c = 1
        ln_inv_eta = math.sqrt(ln_X) / (math.log(ln_X) ** 2.5)
        ln_R_needed = 3.0 * ln_M + 2.0 * ln_inv_eta
        # Actual harvester R = L[1/2, 5] easily satisfies R >> M^3 eta_X^{-2}
        assert ln_R_actual > ln_R_needed + 50.0
        # Asymptotically (e.g. bits >= 8192), M >> (ln X)^{10}, so M^2 / (M (ln X)^10) -> +inf!
        if bits >= 8192:
            assert 2.0 * ln_M - ln_R_claimed > 10.0
    print("  1C. Asymptotic check confirmed: R = M*(ln X)^10 fails E2/E5 (M^2/R -> inf),")
    print("      while actual harvester R = L_X[1/2, 5] >> M^3 * eta_X^{-2} closes scalar Bernstein! [OK]")


# ============================================================================
# TEST 2: M1 — Theorem 1.2(a) & Section 5 Exponents & Chebyshev
# ============================================================================
def test_2_m1_euler_product_bounds():
    print("\n" + "=" * 78)
    print("TEST 2 (M1): Theorem 1.2(a) & Section 5 Exponents, Margins, and Chebyshev")
    print("=" * 78)

    # Exact Fraction verification of Montgomery zero-density exponents
    sigma = Fraction(19, 20)
    T_exp = Fraction(1, 10)
    mont_exp = (3 * (1 - sigma)) / (2 - sigma)
    assert mont_exp == Fraction(1, 7)
    zd_count_exp = (2 + T_exp) * mont_exp
    assert zd_count_exp == Fraction(3, 10)  # X^{0.3} * (ln X)^9 << X^{0.31}
    exc_frac_exp = zd_count_exp - 1
    assert exc_frac_exp == Fraction(-7, 10)  # < -0.69 -> O(X^{-0.69})

    # Range 2 explicit formula: t in [X^{1/4}, Z], T = X^{1/10}
    W_exp = Fraction(1, 4)
    psi_saving = min((1 - sigma) * W_exp, T_exp)
    assert psi_saving == Fraction(1, 80)  # t * X^{-1/80} * (ln X)^6
    sigma2_sq_exp = 2 * psi_saving
    assert sigma2_sq_exp == Fraction(1, 40)
    Y_max_exp = Fraction(1, 60)
    margin_exp = sigma2_sq_exp - Y_max_exp
    assert margin_exp == Fraction(1, 120) > 0  # full X^{1/120} polynomial margin!

    # Range 1 off-diagonal check: (sum_{p <= X^{1/4}} p^{-1/2})^2 ~ X^{1/4} / (ln X)^2
    # so (ln X) * (...) ~ X^{1/4} / ln X << X^{1/2} / ln X << X / (Y ln Y) for Y <= X^{1/4}
    assert Fraction(1, 4) < Fraction(1, 2) < 1 - Y_max_exp

    # Range 3: Z = exp((ln X)^3) vs Z = exp((ln X)^2)
    # At Z = exp((ln X)^3), exp(-c'' sqrt(ln Z)) = exp(-c'' (ln X)^{3/2}) beats X^{-A} for EVERY c'' > 0, A > 0
    for c_dbl_prime in [1e-4, 1e-2, 0.1]:
        # Even for tiny c'' = 1e-4, sqrt(ln Z) = (ln X)^{3/2} eventually exceeds A * ln X
        ln_X_thresh = (10.0 / c_dbl_prime) ** 2
        assert c_dbl_prime * (ln_X_thresh ** 1.5) >= 10.0 * ln_X_thresh

    # Chebyshev equivalence check: |ln(h/h_tilde)| <= eta/2 => |h_tilde/h - 1| <= eta for eta in (0, 1/2)
    for eta in np.linspace(1e-4, 0.5, 500):
        for x in [-eta / 2.0, eta / 2.0]:
            rel_err = abs(math.exp(x) - 1.0)
            assert rel_err <= eta, f"Failed at eta={eta}, x={x}: {rel_err}"

    # Part (b) rounding check: |h_tilde/h - 1| < 1/(3*L) and 1 <= I <= L => |I*h/h_tilde - I| < 1/2
    for L in [1.0, 2.0, 10.0, 1e6]:
        delta = 0.999999 / (3.0 * L)
        for sign in [-1.0, 1.0]:
            ratio = 1.0 + sign * delta
            err = L * abs(1.0 / ratio - 1.0)
            assert err < 0.5

    print(f"  2A. Montgomery: (2 + 1/10)*(1/7) = {zd_count_exp} => exc fraction O(X^{{-0.69}}) [OK]")
    print(f"  2B. Range 2: saving X^{{-{psi_saving}}}, squared X^{{-{sigma2_sq_exp}}}, margin over Y<=X^{{1/60}} is X^{{{margin_exp}}} [OK]")
    print("  2C. Range 3 (Z=exp((ln X)^3)), Chebyshev implication, and rounding exactness verified [OK]")


# ============================================================================
# TEST 3: M2 + Minor 3 — Theorem 2.2, Theorem 1.3, & Paper #1 v2 Cross-Refs
# ============================================================================
def test_3_m2_loewner_weyl_and_crossrefs():
    print("\n" + "=" * 78)
    print("TEST 3 (M2): Loewner Bounds, Weyl Thresholds, H^{>=2}, & Paper #1 v2 Refs")
    print("=" * 78)

    # 3A. Exact rational threshold arithmetic (Theorem 2.2 & Theorem 1.3)
    diag_lb = Fraction(3, 8)
    dirty_ub = Fraction(3, 64)
    peel_ub = Fraction(1, 8)
    pruned_lb = diag_lb - dirty_ub - peel_ub
    assert pruned_lb == Fraction(13, 64)
    assert pruned_lb > Fraction(3, 16)  # margin 1/64 > eta_X

    hge2_ub = Fraction(3, 32)
    single_mult_lb = pruned_lb - hge2_ub
    assert single_mult_lb == Fraction(7, 64)
    assert single_mult_lb > Fraction(1, 16)
    assert Fraction(1, 16) / 4 == Fraction(1, 64) > Fraction(1, 65)
    assert Fraction(2, 97) > Fraction(1, 65)  # Case 1 of Theorem 1.3 (p <= 97)

    # 3B. Exact H^{>=2}_pp Zone-1 main term ratio across p in [100, B] for BOTH p <= sqrt(B) and p > sqrt(B)
    B = 100000
    alpha = 0.90
    max_ratio_le_sqrtB = 0.0
    max_ratio_gt_sqrtB = 0.0
    for p in sieve_primes(B):
        if p < 100:
            continue
        t = p ** (-alpha)
        ep = int(math.floor(math.log(B) / math.log(p)))
        # Exact truncated numerator sum over e >= 2:
        # v_p^{<=B}(y)^2 * 1_{p^2 | y} = sum_{e=2}^{ep} (e^2 - (e-1)^2 1_{e>=3}) * 1_{p^e | y} if ep >= 2
        # else (ep == 1, i.e., p > sqrt(B)): v_p^{<=B}(y)^2 * 1_{p^2 | y} = 1 * 1_{p^2 | y}!
        if ep >= 2:
            num = 4.0 * (t ** 2) + sum((2 * e - 1) * (t ** e) for e in range(3, ep + 1))
        else:
            num = 1.0 * (t ** 2)  # Note: strictly smaller than 4*t^2!
        denom = t * (1.0 + t) / ((1.0 - t) ** 2)  # c_p * p^{-alpha} = w_p / 2
        ratio = num / denom
        closed_form = (4 * t - 3 * t * t + t ** 3) / (1 + t)
        if ep >= 2:
            assert ratio <= closed_form + 1e-15
            max_ratio_le_sqrtB = max(max_ratio_le_sqrtB, ratio)
        else:
            assert ratio < closed_form  # confirms line 468 '=' is strictly '<=' for p > sqrt(B)
            max_ratio_gt_sqrtB = max(max_ratio_gt_sqrtB, ratio)
        # Even with Delta_loc = 1.15, stays < 0.071 < 3/32 = 0.09375
        assert 1.15 * ratio < 0.071 < float(hge2_ub)

    print(f"  3A. Exact rational thresholds: 13/64 > 3/16, 7/64 > 1/16, 1/64 > 1/65 [OK]")
    print(f"  3B. H^{{>=2}} ratio (alpha=0.90): max(p<=sqrt B)={max_ratio_le_sqrtB:.5f}, max(p>sqrt B)={max_ratio_gt_sqrtB:.5f} (< 0.071 < 3/32) [OK]")

    # 3C. Live Cauchy-Schwarz Loewner dominance for H^{dirty,<=B} on odd & even discriminants
    B_live = 47
    primes_live = sieve_primes(B_live)
    for name, D, is_even in [("odd D=10003", 10003, False), ("even D=10004", 10004, True), ("even D=10024", 10024, True)]:
        split_p = [p for p in primes_live if kronecker_symbol(-D, p) == 1]
        M_loc = len(split_p)
        H_trunc = np.zeros((M_loc, M_loc))
        H_clean = np.zeros((M_loc, M_loc))
        H_dirty = np.zeros((M_loc, M_loc))
        H_ge2_all = np.zeros(M_loc)
        H_ge2_clean = np.zeros(M_loc)
        # Canonical roots
        roots = {}
        for p in split_p:
            if p == 2:
                roots[2] = None
            elif not is_even:
                for b in range(1, p, 2):
                    if (b * b + D) % p == 0:
                        roots[p] = b
                        break
            else:
                m = D // 4
                for b in range(1, (p + 1) // 2):
                    if (b * b + m) % p == 0:
                        roots[p] = b
                        break
        max_y = 0
        for x in range(1, 2000):
            y = (x * x + D // 4) if is_even else (x * x + x + (1 + D) // 4)
            max_y = max(max_y, y)
            tmp = y
            vals = {}
            for p in primes_live:
                e = 0
                while tmp % p == 0:
                    tmp //= p
                    e += 1
                if e > 0:
                    vals[p] = e
            if tmp != 1:
                continue  # not B-smooth
            is_clean = all(p ** e <= B_live for p, e in vals.items())
            vec = np.zeros(M_loc)
            for idx, p in enumerate(split_p):
                e = vals.get(p, 0)
                if e == 0:
                    continue
                ep_max = int(math.floor(math.log(B_live) / math.log(p)))
                v_tr = min(e, ep_max)
                if p == 2:
                    tau = 1 if x % 2 == 0 else -1
                elif not is_even:
                    tau = 1 if (2 * x + 1 - roots[p]) % p == 0 else -1
                else:
                    tau = 1 if (x - roots[p]) % p == 0 else -1
                vec[idx] = tau * v_tr
                if e >= 2:
                    H_ge2_all[idx] += v_tr * v_tr
                    if is_clean:
                        H_ge2_clean[idx] += e * e
            outer = np.outer(vec, vec)
            H_trunc += outer
            if is_clean:
                H_clean += outer
            else:
                H_dirty += outer

        omega_max = int(math.ceil(math.log2(2 * max_y)))
        assert np.allclose(H_trunc, H_clean + H_dirty)
        # Check Loewner dominance: 0 <= H_dirty <= omega_max * diag(H_dirty)
        eig_dirty = np.linalg.eigvalsh(H_dirty)
        assert eig_dirty[0] >= -1e-9
        diff_loewner = omega_max * np.diag(np.diag(H_dirty)) - H_dirty
        assert np.linalg.eigvalsh(diff_loewner)[0] >= -1e-9
        # Check pointwise H^{>=2}_all >= H^{>=2}_clean
        assert np.all(H_ge2_all >= H_ge2_clean - 1e-12)
    print("  3C. Live odd & even discriminants: H_trunc=H_clean+H_dirty, Loewner bound, H^{>=2} dominance [OK]")

    # 3D. Verify Paper #1 v2 cross-references match exact theorem/lemma numbering
    with open("paper/almost_all_deterministic_l12_factoring_v2.tex") as f:
        p1_text = f.read()
    sec, thm = 0, 0
    p1_items = {}
    for line in p1_text.splitlines():
        if re.search(r"\\section(?:\[.*?\])?\{", line):
            sec += 1
            thm = 0
        m = re.search(r"\\begin\{(theorem|lemma|proposition|corollary|remark)\}(?:\[(.*?)\])?", line)
        if m:
            thm += 1
            p1_items[f"{m.group(1).title()} {sec}.{thm}"] = m.group(2) or ""
    assert "Proposition 4.1" in p1_items and "biased" in p1_items["Proposition 4.1"]
    assert "Lemma 5.1" in p1_items and "clean" in p1_items["Lemma 5.1"].lower()
    assert "Lemma 5.6" in p1_items and "Mellin" in p1_items["Lemma 5.6"]
    assert "Theorem 5.7" in p1_items and "Four-Event" in p1_items["Theorem 5.7"]
    assert "Theorem 6.2" in p1_items and "Peeling" in p1_items["Theorem 6.2"]
    print("  3D. Paper #1 v2 cross-references (Prop 4.1, Lem 5.1, Lem 5.6, Thm 5.7, Thm 6.2) verified [OK]")


# ============================================================================
# TEST 4: M3 — Lemma 2.1 Mellin Proof Edge Cases (including r = 2)
# ============================================================================
def test_4_m3_mellin_edge_cases():
    print("\n" + "=" * 78)
    print("TEST 4 (M3): Lemma 2.1 Root Counts, (d, m1)>1 Vanishing, E_d(s), & r=2")
    print("=" * 78)

    # Representative fundamental discriminants covering all residue/ramification classes:
    # -D = -15 (odd, D=15=3*5, D=7 mod 8 -> 2 splits, 3,5 ramify, 7 inert, 11 inert, 13 inert, 17 splits)
    # -D = -35 (odd, D=35=5*7, D=3 mod 8 -> 2 inert, 3 splits, 5,7 ramify)
    # -D = -20 (even, m=5=1 mod 4 -> 2,5 ramify, 3 splits, 7 splits, 11 inert)
    # -D = -24 (even, m=6=2 mod 4 -> 2,3 ramify, 5 splits, 7 splits, 11 splits)
    cases = [
        ("odd D=7 mod 8 (-15)", 15, False),
        ("odd D=3 mod 8 (-35)", 35, False),
        ("even m=1 mod 4 (-20)", 20, True),
        ("even m=2 mod 4 (-24)", 24, True),
    ]

    def rho_y(D: int, is_even: int, mod: int) -> int:
        cnt = 0
        for x in range(mod):
            val = (x * x + D // 4) if is_even else (x * x + x + (1 + D) // 4)
            if val % mod == 0:
                cnt += 1
        return cnt

    for label, D, is_even in cases:
        for r in [2, 3, 5, 7, 11]:
            diffs = [rho_y(D, is_even, r**j) - rho_y(D, is_even, r ** (j - 1)) for j in range(1, 5)]
            if D % r != 0:
                chi = kronecker_symbol(-D, r)
                assert diffs == [chi, 0, 0, 0], f"{label} r={r}: got {diffs}"
            else:
                assert diffs == [0, -1, 0, 0], f"{label} r={r}: got {diffs}"

    # Verify (d, m1) > 1 vanishing explicitly for p = 2 (D = 15 = 7 mod 8, 2 splits!) and odd split primes
    for D, is_even, p in [(15, False, 2), (35, False, 3), (20, True, 3), (24, True, 5)]:
        assert kronecker_symbol(-D, p) == 1
        for e in [1, 2]:
            for j in [1, 2]:
                assert rho_y(D, is_even, p ** (e + j)) == 2
                assert rho_y(D, is_even, p ** (e + j - 1)) == 2
                # Direct Ramanujan sum check: sum_{x mod p^{e+j}, p^e | y_x} c_{p^j}(y_x / p^e) == 0
                mod = p ** (e + j)
                rsum = 0
                for x in range(mod):
                    val = (x * x + D // 4) if is_even else (x * x + x + (1 + D) // 4)
                    if val % (p**e) == 0:
                        qval = val // (p**e)
                        c_pj = (p**j if qval % (p**j) == 0 else 0) - (p ** (j - 1) if qval % (p ** (j - 1)) == 0 else 0)
                        rsum += c_pj
                assert rsum == 0

    # Verify Dirichlet series identity E_d(s) for d = d0 * k^2 (including r = 2 in both d0 and k!)
    B_dir = 13
    primes_dir = sieve_primes(B_dir)

    def mu_over_phi(n: int) -> float:
        # mu(n) / phi(n) for squarefree n, 0 otherwise
        res = 1.0
        tmp = n
        for p in primes_dir:
            if tmp % p == 0:
                tmp //= p
                if tmp % p == 0:
                    return 0.0
                res *= -1.0 / (p - 1)
        assert tmp == 1
        return res

    # Generate all B_dir-smooth numbers up to large cutoff for high-accuracy Dirichlet series check
    smooths = [1]
    for p in primes_dir:
        new_s = []
        for x in smooths:
            v = x
            while v <= 200000:
                new_s.append(v)
                v *= p
        smooths = new_s
    smooths.sort()

    s = complex(1.6, 0.7)
    zeta_B = 1.0 + 0j
    for p in primes_dir:
        zeta_B /= 1.0 - p ** (-s)

    for d0, k in [(2, 1), (1, 2), (3, 2), (2, 3), (5, 2 * 3)]:
        d = d0 * k * k
        lhs = sum(mu_over_phi(d // math.gcd(d, z)) * (z ** (-s)) for z in smooths)
        Ed = 1.0 + 0j
        for p in primes_dir:
            if d0 % p == 0:
                Ed *= (p ** (1 - s) - 1) / (p - 1)
            elif k % p == 0:
                Ed *= (p ** (-s)) * (p ** (1 - s) - 1) / (p - 1)
        rhs = zeta_B * Ed
        assert abs(lhs - rhs) < 1e-4, f"d0={d0}, k={k}: lhs={lhs}, rhs={rhs}"

    # Verify vertical-tail product bound prod_{r <= Q} (1 + 3/(r-1) + 3/(r^alpha (r-1))) << (ln Q)^3
    alpha_tail = 0.85
    ratios = []
    for Q in [100, 1000, 10000]:
        log_prod = sum(math.log(1.0 + 3.0 / (r - 1) + 3.0 / ((r**alpha_tail) * (r - 1))) for r in sieve_primes(Q))
        ratios.append(math.exp(log_prod) / (math.log(Q) ** 3))
    # Constant ratio stabilizes cleanly (confirming exact exponent 3!)
    assert max(ratios) / min(ratios) < 2.0

    print("  4A. All 4 discriminant classes & r in {2,3,5,7,11}: exact root diffs & (d,m1)>1 vanishing [OK]")
    print(f"  4B. E_{{d0 k^2}}(s) verified at complex s (incl. r=2 in d0 and k); tail/(ln Q)^3 = {[round(x,1) for x in ratios]} [OK]")


# ============================================================================
# TEST 5: M4 — RSW (1993) Base Set Bias on Z/(p-1)Z (Adversarial Frequencies)
# ============================================================================
def test_5_m4_rsw93_bias():
    print("\n" + "=" * 78)
    print("TEST 5 (M4): RSW (1993) Base Set Bias on Z/(p-1)Z with Q = Theta(ln p)")
    print("=" * 78)

    # First verify our elementary analytical proof for ANY N = p - 1 and Q = C * ln p:
    # For fixed K = 20, bad primes q in [Q, 2Q] have d_{j,q} <= K, count <= (2K+1) * ln((K+1)*p) / ln Q.
    # Verify exact closed-form geometric series identity for single prime q not dividing N!
    for p, label in [
        (2039, "safe prime 2*1019+1"),
        (2521, "highly composite p-1=2^3*3^2*5*7"),
        (4099, "2*3*683+1"),
        (10007, "safe prime 2*5003+1"),
    ]:
        N = p - 1
        # Choose Q = ceil(18 * ln p) (still Theta(ln p)!)
        Q = max(50, int(math.ceil(18.0 * math.log(p))))
        q_list = [q for q in sieve_primes(2 * Q) if q >= Q and N % q != 0]
        S_init = []
        for q in q_list:
            for a in range(q):
                S_init.append((a * N) // q)

        # Verify exact FFT bias across ALL 1 <= j <= N-1
        counts = np.zeros(N, dtype=float)
        for s_val in S_init:
            counts[s_val % N] += 1.0
        fft_vals = np.abs(np.fft.fft(counts)) / len(S_init)
        max_bias = float(np.max(fft_vals[1:]))
        worst_j = int(np.argmax(fft_vals[1:]) + 1)
        assert max_bias <= 0.1, f"{label}: bias={max_bias} > 0.1 at j={worst_j}"

        # Also cross-check our exact geometric-series formula on a single prime q and adversarial j = N - q
        q0 = q_list[0]
        j_adv = N - q0
        direct_sum = sum(cmath.exp(2j * math.pi * j_adv * ((a * N) // q0) / N) for a in range(q0)) / q0
        invN = pow(N, -1, q0)
        m_jq = (j_adv * invN) % q0
        assert m_jq == 1
        theta = (m_jq - j_adv / N) / q0
        geom_sum = sum(cmath.exp(2j * math.pi * r * theta) for r in range(q0)) / q0
        assert abs(direct_sum - geom_sum) < 1e-11
        assert abs(direct_sum) > 0.99  # single prime q0 has ~1 bias at j = N - q0, averaged out across [Q, 2Q]!

        print(f"  5. p={p:5d} ({label:33s}): Q={Q:3d}, |S|={len(S_init):5d}, exact max bias={max_bias:.4f} <= 0.1 (worst j={worst_j}) [OK]")


# ============================================================================
# TEST 6: M5 (Kowalski-Michel), Harper BV alpha_0 Cutoff, & LaTeX Audit
# ============================================================================
def test_6_m5_harper_and_latex_audit():
    print("\n" + "=" * 78)
    print("TEST 6 (M5 & Minor Audits): Kowalski-Michel, Harper BV, & LaTeX Leftovers")
    print("=" * 78)

    # 6A. Kowalski-Michel (2002) Theorem 2 exact arithmetic
    n, A, d = 2, 1, Fraction(3, 2)
    c0_prime = Fraction(5 * n * A, 2) + d
    assert c0_prime == Fraction(13, 2)
    c0 = 7
    assert c0 > c0_prime
    delta1 = Fraction(1, 28)
    sigma = 1 - delta1
    km_exp = c0 * (1 - sigma) / (2 * sigma - 1)
    assert km_exp == Fraction(7, 26)
    assert km_exp < Fraction(1, 2) < Fraction(51, 100)
    print(f"  6A. Kowalski-Michel: c0'={c0_prime}, c0={c0}, delta1={delta1} => X^{{{km_exp}}} << X^{{0.51}} [OK]")

    # 6B. Harper (2012) BV main-term lower bound & alpha_0 cutoff audit (line 861)
    # Check sum_{d >= 3 odd squarefree} 1/(d*phi(d)) < 0.35 => main term >= 0.65*(Psi(X/2,B)-Psi(X/4,B))
    prod_odd = 1.0
    for p in sieve_primes(50000):
        if p >= 3:
            prod_odd *= 1.0 + 1.0 / (p * (p - 1))
    sum_ge3 = prod_odd - 1.0
    assert sum_ge3 < 0.35, f"sum_ge3={sum_ge3}"

    # Verify hardcoded d <= L_X[1/2, 2] fails when alpha_0 <= 1/4, while d <= L_X[1/2, 1/(2*alpha_0)+1] succeeds!
    for alpha0 in [0.5, 0.25, 0.1]:
        psi_exp = -1.0 / (2.0 * alpha0)
        hardcoded_tail_exp = -2.0
        repaired_tail_exp = -(1.0 / (2.0 * alpha0) + 1.0)
        if alpha0 <= 0.25:
            assert hardcoded_tail_exp >= psi_exp  # fails to beat Psi(X, B) when alpha0 <= 0.25!
        else:
            assert hardcoded_tail_exp < psi_exp
        assert repaired_tail_exp == psi_exp - 1.0 < psi_exp  # works for ALL alpha0 > 0!
    print(f"  6B. Harper BV: sum_{{d>=3 odd sqf}} 1/(d*phi(d)) = {sum_ge3:.4f} < 0.35; alpha0<=1/4 cutoff issue verified [OK]")

    # 6C. Programmatic LaTeX consistency audit on Paper #2
    with open("paper/almost_all_deterministic_class_group_structure.tex") as f:
        lines = f.readlines()
    text = "".join(lines)

    labels = set(re.findall(r"\\label\{([^}]+)\}", text))
    refs = set(re.findall(r"\\(?:eq)?ref\{([^}]+)\}", text))
    bibs = set(re.findall(r"\\bibitem\{([^}]+)\}", text))
    cites = {c.strip() for grp in re.findall(r"\\cite(?:\[[^\]]*\])?\{([^}]+)\}", text) for c in grp.split(",")}
    assert len(refs - labels) == 0, f"Missing labels: {refs - labels}"
    assert len(cites - bibs) == 0, f"Missing bibs: {cites - bibs}"
    assert len(bibs - cites) == 0, f"Unused bibs: {bibs - cites}"

    # Confirm exact line locations of Round-2 minor typos discovered during audit
    assert "Effective" in lines[12] and "pdftitle" in lines[12]        # L13: leftover Effective in pdftitle
    assert "t_0^\\alpha" in lines[398]                                  # L399: t_0^\alpha instead of t_0^{\alpha-1}
    assert "\\exp((\\ln X)^2)" in lines[722]                            # L723: leftover Z = exp((ln X)^2)
    assert "H^{\\mathrm{pruned}}_{pp} =" in lines[773]                  # L774: '=' instead of '\ge'
    assert "M(\\ln X)^{10}" in lines[870] and "M(\\ln X)^{10}" in lines[880]  # L871, L881: insufficient R threshold

    print("  6C. LaTeX audit: 0 missing labels, 0 missing/unused bibs; all Round-2 line numbers confirmed [OK]")


def main():
    t0 = time.time()
    test_1_f1_adversary_and_concentration()
    test_2_m1_euler_product_bounds()
    test_3_m2_loewner_weyl_and_crossrefs()
    test_4_m3_mellin_edge_cases()
    test_5_m4_rsw93_bias()
    test_6_m5_harper_and_latex_audit()
    print("\n" + "=" * 78)
    print(f"ALL SECOND-ROUND REFEREE RE-AUDIT TESTS PASSED in {time.time() - t0:.2f}s (exit 0).")
    print("=" * 78)


if __name__ == "__main__":
    main()
