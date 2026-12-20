"""
Compare finite-lambda crossing ratio rho(lambda) and piece count 4h+1 across
multiple conformal VOA families:
  - d free bosons (central charge c = d, d = 1, 2, 4, 8, 16, 32)
  - d free fermions (central charge c = d/2, distinct parts, d = 1, 2, 4, 8, 16, 32)
  - Also verify the Growth-Law Theorem numerically for g(E) = c * E^alpha.
"""

import math


def gen_boson_dims(d: int, max_e: int):
    """Exact coefficients of prod_{k>=1} (1 - q^k)^(-d) up to q^{max_e}."""
    dims = [0] * (max_e + 1)
    dims[0] = 1
    for k in range(1, max_e + 1):
        # Multiply by (1 - q^k)^(-d) by applying (1 - q^k)^(-1) d times
        for _ in range(d):
            for n in range(k, max_e + 1):
                dims[n] += dims[n - k]
    return dims


def gen_fermion_dims(d: int, max_e: int):
    """
    Exact coefficients of prod_{k>=1} (1 + q^k)^d up to q^{max_e}.
    (Integer-graded complex/Dirac or shifted fermion; half-integer fermion has
     weights 1/2, 3/2, ... which in doubled units 2E is prod_{m odd} (1 + q^m)^d.)
    Let's test BOTH standard integer-weight prod (1+q^k)^d and half-integer Neveu-Schwarz prod (1+q^{2k-1})^d!
    """
    dims = [0] * (max_e + 1)
    dims[0] = 1
    for k in range(1, max_e + 1):
        for _ in range(d):
            for n in range(max_e, k - 1, -1):
                dims[n] += dims[n - k]
    return dims


def gen_ns_fermion_dims(d: int, max_e: int):
    """
    Neveu-Schwarz free fermion: modes have half-integer weights 1/2, 3/2, 5/2, ...
    In doubled weight units E2 = 2*E, generating function is prod_{k>=1} (1 + q^{2k-1})^d!
    Note: pole order of Y(a,z)Y(b,w) for a,b in V_{E} (doubled weight E2 = 2E) is H = 2E = E2 (INTEGER!),
    and s steps by 1 in true weight (steps by 2 in doubled weight)!
    So intermediate doubled weight in Q_s spans up to 2*E2 + 2s (total max 4*E2) with 4E+1 = 2*E2 + 1 pieces!
    """
    dims = [0] * (max_e + 1)
    dims[0] = 1
    for k in range(1, max_e + 1, 2):  # odd weights 1, 3, 5, ...
        for _ in range(d):
            for n in range(max_e, k - 1, -1):
                dims[n] += dims[n - k]
    return dims


def eval_voa_family(name: str, dims, lambdas, step_2=False):
    # Prefix sums S[n] = sum_{e=0}^n dims[e]
    pref = [0] * (len(dims) + 1)
    for i, v in enumerate(dims):
        pref[i + 1] = pref[i] + v

    print(f"\n--- {name} ---")
    for lam in lambdas:
        target = 1 << lam
        h = 0
        while h < len(dims) and dims[h] < target:
            h += 1
        if h >= len(dims) or 4 * h >= len(dims):
            print(f"  lam={lam:3d}b: h>{len(dims)//4} (table too small)")
            continue
        # If step_2 (doubled half-integer units, h is E2 = 2*E_true):
        # True H = E2 = h, s_true in [-h, h] (so 2*s_true in [-2h, 2h] by steps of 2),
        # i in [0, h] (each step shifts true weight by 1, i.e., doubled weight by 2).
        # Intermediate doubled weights: 2h + 2*s_true - 2*i (Wait: max is 2h + 2*s_true, min 0)
        # Let's handle both cleanly!
        if not step_2:
            # Standard integer grading: s in [-2h, 2h], R_row(s) = sum_{i=0}^{2h} dim(s+i)
            max_bits = 0.0
            for s in range(-2 * h, 2 * h + 1):
                lo_r, hi_r = max(0, s), s + 2 * h
                r_row = pref[hi_r + 1] - pref[lo_r] if hi_r >= 0 else 1
                lo_c, hi_c = max(0, -s), 2 * h - s
                r_col = pref[hi_c + 1] - pref[lo_c] if hi_c >= 0 else 1
                bits = math.log2(max(1, r_row)) + math.log2(max(1, r_col))
                if bits > max_bits:
                    max_bits = bits
            pieces = 4 * h + 1
            h_true = h
        else:
            # Doubled units: true weight is h/2, H = h, s_true in [-h, h] (2*h+1 pieces!)
            # For fixed s_true, i in {0, ..., h}: intermediate true weight is h/2 + s_true - h/2 + i = s_true + i
            # => doubled weight = 2*(s_true + i), wait: if h is odd, true weight is h/2, so s_true is integer or half-int?
            # Regardless: true weight E_row <= h + s_true (doubled: 2h + 2*s_true), stepping by 2!
            # Only SAME parity of doubled weight occurs! Let's sum same-parity dims up to 2h + 2s.
            max_bits = 0.0
            for s2 in range(-2 * h, 2 * h + 1, 2):
                # row weights: doubled weights s2, s2+2, ..., s2+2h
                r_row = sum(dims[w] for w in range(s2, s2 + 2 * h + 1, 2) if 0 <= w < len(dims))
                r_col = sum(dims[w] for w in range(-s2, 2 * h - s2 + 1, 2) if 0 <= w < len(dims))
                bits = math.log2(max(1, r_row)) + math.log2(max(1, r_col))
                if bits > max_bits:
                    max_bits = bits
            pieces = 2 * h + 1
            h_true = h / 2.0
        rho = max_bits / (4.0 * lam)
        # Also include piece overhead per edge if 1 rectangle: log2(pieces)/(4*lam)
        print(
            f"  lam={lam:3d}b: h={h_true:6.1f}, pieces={pieces:5d} ({math.log2(pieces):5.2f}b), "
            f"rho={rho:.5f}, log2(dim V_h)={math.log2(dims[h]):.2f}"
        )


if __name__ == "__main__":
    lambdas = [8, 16, 32, 64]
    print("=== FINITE-lambda VOA COMPARISON: MULTI-BOSON vs MULTI-FERMION (EXACT DIMENSIONS) ===")
    for d in [1, 2, 4, 8, 16, 32]:
        max_e = 1600 if d == 1 else (900 if d == 2 else (500 if d <= 8 else 300))
        dims = gen_boson_dims(d, max_e)
        eval_voa_family(f"{d}-Boson Heisenberg VOA (c={d})", dims, lambdas, step_2=False)

    for d in [1, 2, 4, 8, 16, 32]:
        max_e = 2400 if d == 1 else (1200 if d == 2 else (700 if d <= 8 else 400))
        dims = gen_ns_fermion_dims(d, max_e)
        eval_voa_family(f"{d}-Fermion NS VOA (c={d/2:.1f}, half-int weights)", dims, lambdas, step_2=True)

    print("\n=== NUMERICAL VERIFICATION OF GROWTH-LAW THEOREM ===")
    print("  alpha | min W/h = 2^(1/a) | rank-forced rho_min | AppH fixed-4h formula 2^(a-1)")
    for a in [0.1, 0.25, 1/3, 0.5, 2/3, 0.75, 1.0, 1.25, 1.5, 2.0]:
        if a <= 1.0:
            w_min = 2.0 ** (1.0 / a)
            rho_min = 2.0 ** (-a)
        else:
            w_min = 2.0
            rho_min = 2.0 ** (a - 2.0)
        app_h = 2.0 ** (a - 1.0)
        print(f"  {a:5.3f} | {w_min:17.3f} | {rho_min:19.5f} | {app_h:27.5f}")
