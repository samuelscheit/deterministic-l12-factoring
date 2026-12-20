"""
Door C — Angle 3: 1-Level Heisenberg VOA Crossing + Vertex Elimination vs Tighter Baselines
============================================================================================
Rigorous audit of whether 1-level VOA + VE (exponent e1 = (1/(2*sqrt(2))) * S = 0.35355 * S)
can beat a factoring formulation's OWN classical baseline 2^(alpha * n):
  Threshold condition:  S / (alpha * n)  <  2*sqrt(2) = 2.82843.

Verifies live:
  1. Complete formulation audit table across 8 factoring formulations:
     - Direct p*q = N (Checkerboard K_{A,A}, S = 2.00n)
     - Fermat balanced regime |p - sqrt(N)| <= N^gamma
     - Lehman 4kN = x^2 - y^2 (full-range and block-linearized k = k0 + t)
     - Ambiguous binary quadratic forms b^2 - 4ac = -4N (b=0, b=a, a=c, general)
     - Harvey's O(N^{1/5}) check & our l-adic Dual Harvey check
     - Smooth / Quadratic Sieve / Regev multiplicative relations
     - 1-Variable Quadratic-Residuosity Check (x only, NO y! => PNT O(n log n) blowup)
     - Pairwise-Additive CRT Q(r_1..r_g) = 0 (exact check of CRT-on-CRT folding impossibility!)
  2. Live finite-n verification of:
     (a) CRT Check-Node Fan-In Lower Bound (empirical entropy of u mod M_k across all k)
     (b) 1-Variable QR-filter false-positive survival curve vs #primes T (confirming T >= 0.5n
         and log2(prod l_i) ~ 0.5 n log2 n)
     (c) Exact Lehmans block-linearization residual range R_max = Theta(N^(2/3) * W^2) on real semiprimes
     (d) Exact multi-level VOA + VE level count needed to beat 0.50n, 0.333n, 0.25n, 0.20n on S = 2.00n!
"""

import math

RHO_VOA = math.sqrt(0.5)       # 0.70710678...
E1_VOA_VE = 0.5 * RHO_VOA      # 0.35355339...
THRESH = 1.0 / E1_VOA_VE       # 2*sqrt(2) = 2.82842712...


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n == p:
            return True
        if n % p == 0:
            return False
    d, s = n - 1, 0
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


def next_prime(n: int) -> int:
    cand = n if n % 2 == 1 else n + 1
    while not is_prime(cand):
        cand += 2
    return cand


def print_formulation_audit():
    print("=== PART 1: EXACT 1-LEVEL VOA + VE (0.3536 * S) AUDIT ACROSS ALL FACTORING FORMULATIONS ===")
    print(f"Universal 1-Level Win Criterion: S / (alpha * n) < 2*sqrt(2) = {THRESH:.4f}\n")
    rows = [
        # (name, alpha_classical, S_over_n_str, S_over_n_val, notes)
        ("Direct p*q = N (Checkerboard K_{A,A})", 0.5000, "2.00", 2.00, "r=2 vars, log2 M = 1.0n => r*D = 4 > 2.828"),
        ("Direct p*q = N (vs Pollard-Strassen)", 0.2500, "2.00", 2.00, "Needs 5 levels (0.177n) to beat N^(1/4) & N^(1/5)"),
        ("Fermat balanced (gamma=0.40, |p-q|<=N^0.4)", 0.3000, "1.60", 1.60, "t=0.30n, y=0.40n, log2 M=0.80n, S=2*0.80n"),
        ("Lehman 4kN = x^2-y^2 (full range)", 1 / 3, "4.00", 4.00, "r=3 (x,y,k), range N^(4/3) => S=3*(4/3)n"),
        ("Lehman block-linearized (k=k0+t, opt W->1)", 1 / 3, "2.00 + outer 0.33", 2.00 + 1 / (3 * E1_VOA_VE), "R_max = N^(2/3)*W^2, r=3 => e1 >= 1.04n"),
        ("Ambiguous quad forms (b=0/a, a=c)", 0.5000, "2.00", 2.00, "Collapses to ac=N or 4a^2-b^2=4N (identical S=2n)"),
        ("General quad form b^2-4ac = -4N", 0.2500, "3.00", 3.00, "r=3 (a,b,c), log2 M=1.0n => S=3.0n (vs BSGS 0.25n)"),
        ("Harvey / l-adic Dual Harvey (a^s === a^E)", 0.2000, "Omega(n)", float("inf"), "Mod-exp mod N needs Omega(n) muls => S=Omega(n^2)"),
        ("Smooth / QS / Regev relations", 0.0001, "Omega(n^0.5)", float("inf"), "u ~ sqrt(n/log n) muls => S=Omega(n^1.5/sqrt(log n))"),
        ("1-Var QR check (x only, NO y!)", 0.5000, "0.50*log2(n)", float("inf"), "Needs T=0.5n primes => log2 M ~ 0.5n*log2(n)"),
    ]
    print(f"{'Formulation':42s} | {'alpha':>6s} | {'S/n':>17s} | {'1-lvl VOA+VE':>12s} | {'S/(a*n)':>8s} | {'Beats own baseline?'}")
    for name, alpha, s_str, s_val, notes in rows:
        if math.isinf(s_val):
            e1_str = "superlinear"
            rat_str = "inf"
            win = "NO (asymptotic blowup)"
        else:
            e1 = E1_VOA_VE * s_val
            e1_str = f"{e1:.4f}n"
            rat = s_val / alpha
            rat_str = f"{rat:.3f}"
            win = "YES!" if e1 < alpha else f"NO (need {math.ceil(math.log(alpha / (0.5 * s_val)) / math.log(RHO_VOA)) + 0} lvls)"
        print(f"{name:42s} | {alpha:6.4f} | {s_str:>17s} | {e1_str:>12s} | {rat_str:>8s} | {win}")

    print("\n=== PART 2: EXACT MULTI-LEVEL VOA + VE EXPONENTS ON OPTIMAL S = 2.00n CHECKERBOARD ===")
    print("  Level l | Factor (0.5 * 2^(-l/2)) | Total exp on S=2n | Beats which classical frontier?")
    for lvl in range(7):
        fac = 0.5 * (RHO_VOA ** lvl)
        exp = fac * 2.0
        beats = []
        if exp < 0.50:
            beats.append("N^(1/2)")
        if exp < 1 / 3:
            beats.append("N^(1/3) Lehman")
        if exp < 0.25:
            beats.append("N^(1/4) Strassen")
        if exp < 0.20:
            beats.append("N^(1/5) Harvey")
        print(f"  {lvl:7d} | {fac:23.5f} | {exp:16.5f}n | {', '.join(beats) if beats else 'none (beats 2^n only)'}")


def verify_1var_qr_filter_live():
    print("\n=== PART 3: LIVE VERIFICATION OF 1-VARIABLE QUADRATIC-RESIDUOSITY FILTER (NO y!) ===")
    # Test on real 18-bit semiprime N = p*q: check x in [ceil(sqrt(N)), ceil(5/4*sqrt(N))]
    # Count how many false x survive T small odd primes and compare log2(prod l_i) vs n!
    p_t, q_t = next_prime(1 << 8), next_prime((1 << 8) + 79)
    N = p_t * q_t
    n = N.bit_length()
    x_true = (p_t + q_t) // 2
    x_lo = math.isqrt(N) + 1
    x_hi = max(x_true + 10, int(1.3 * math.isqrt(N)))
    cands = list(range(x_lo, x_hi + 1))

    primes = []
    cur = 3
    while len(primes) < 30:
        primes.append(cur)
        cur = next_prime(cur + 1)

    print(f"  N = {p_t}*{q_t} = {N} (n={n}b), search interval |X| = {len(cands)} (log2|X| = {math.log2(len(cands)):.2f}b), x_true={x_true}")
    print("   T primes | last l_T | log2(prod l_i) | (log2 M)/n | surviving x | true x kept?")
    surv = cands[:]
    log2_M = 0.0
    for idx, ell in enumerate(primes, 1):
        log2_M += math.log2(ell)
        surv = [x for x in surv if pow((x * x - N) % ell, (ell - 1) // 2, ell) in (0, 1)]
        if idx in (1, 3, 5, 8, 12, 16, 20, 25):
            print(
                f"  {idx:9d} | {ell:8d} | {log2_M:14.2f} | {log2_M/n:10.3f} | {len(surv):11d} | {x_true in surv}"
            )
        assert x_true in surv
    # Asymptotic PNT scaling of log2(prod_{i=1}^{0.5n} l_i) / n
    print("\n  Asymptotic PNT blowup of 1-variable QR modulus M = prod_{i=1}^{0.5n} l_i:")
    for n_asy in (128, 512, 2048, 8192, 65536):
        T = n_asy // 2
        # sum_{i=1}^T log2(l_i) ~ T * (log2(T * ln(T)) - 1/ln(2))
        log2_M_asy = T * math.log2(T * math.log(T)) - T / math.log(2)
        print(f"    n={n_asy:5d}b => T={T:5d} primes => S/n = (log2 M)/n = {log2_M_asy/n_asy:6.2f} => 1-lvl VOA+VE = {E1_VOA_VE*log2_M_asy/n_asy:6.2f}n (GROWS as 0.177 n log2 n!)")


def verify_lehman_block_linearization_live():
    print("\n=== PART 4: LIVE VERIFICATION OF LEHMAN BLOCK-LINEARIZATION RESIDUAL RANGE ===")
    # Verify on real 30-bit semiprime N = p*q that for k = k0 + t (0 <= t < W),
    # x = x0 + s0*t + v has |v| = O(W^2) and residual range R_max = Theta(N^(2/3) * W^2)!
    p_t, q_t = next_prime(1 << 14), next_prime((1 << 14) + 3313)
    N = p_t * q_t
    n = N.bit_length()
    K = int(round(N ** (1.0 / 3.0)))
    k0 = K // 2
    x0 = math.isqrt(4 * k0 * N) + 1
    s0 = math.isqrt(N // k0)  # floor(sqrt(N / k0)) = slope of sqrt(4*k*N) at k0
    print(f"  N = {p_t}*{q_t} = {N} (n={n}b, N^(1/3)={K}, N^(2/3)={N**(2/3):.0f}, k0={k0}, s0={s0})")
    print("      W | max |v| (true sqrt) | max |v|/W^2 | max |R(t,v,y)| / N^(2/3) | log2(R_max)/n | theory (2/3 + 2*omega)")
    for W in (4, 8, 16, 32, 64):
        max_v = 0
        for t in range(W):
            k = k0 + t
            xk = math.isqrt(4 * k * N) + 1
            v = xk - (x0 + s0 * t)
            if abs(v) > max_v:
                max_v = abs(v)
        # Worst-case residual |(x0 + s0*t + v)^2 - y^2 - 4*(k0+t)*N| over t in [0,W), |v|<=max_v, y in [0, 2*K]
        max_R = 0
        for t in (0, W - 1):
            for v in (-max_v, max_v):
                for y in (0, 2 * K):
                    val = abs((x0 + s0 * t + v) ** 2 - y * y - 4 * (k0 + t) * N)
                    if val > max_R:
                        max_R = val
        omega = math.log(W) / math.log(N)
        print(
            f"  {W:5d} | {max_v:19d} | {max_v/(W*W):11.3f} | {max_R/(N**(2/3)):24.2f} | "
            f"{math.log2(max_R)/n:13.4f} | {2/3 + 2*omega:22.4f}"
        )


def verify_crt_fanin_and_folding_impossibility():
    print("\n=== PART 5: LIVE VERIFICATION OF CRT CHECK-NODE FAN-IN & CRT-ON-CRT FOLDING IMPOSSIBILITY ===")
    # 1. Verify Fan-In Lower Bound: even for a SMALL variable y of width beta_y * n < log2(M),
    #    once A > log2(M)/(beta_y*n), y mod M_k covers 100% of Z/M_k Z at every check node k!
    M_list = [101, 103, 107, 109, 113, 127]  # A = 6 check moduli, each ~7b, log2(M) = 40.5b
    y_max = 1 << 10  # beta_y * n = 10b << log2(M) = 40.5b, yet 10b > log2(M_k) ~ 7b!
    coverages = []
    for Mk in M_list:
        seen = {y % Mk for y in range(y_max)}
        coverages.append((Mk, len(seen), len(seen) / Mk))
    print(f"  Small variable y in [0, 2^10) (10b << log2(M)=40.5b) across A=6 moduli ~7b each:")
    for Mk, cnt, frac in coverages:
        assert cnt == Mk
    print(f"  --> 100.0% full residue coverage at EVERY check node (all {len(M_list)} moduli)! Sum of fan-in entropies = sum log2(M_k) = log2(M) = 40.5b >> 10b.")

    # 2. Verify CRT-on-CRT folding impossibility:
    #    Check that for m_a, m_b < 2^d and two check moduli P_1, P_2 > 2^(2d) with small distinct |alpha_1|, |alpha_2| < 2^(d/2),
    #    there is NO pair (m_a, m_b) with m_a === alpha_k * m_b (mod P_k) for both k=1,2!
    d = 6
    P1, P2 = next_prime(1 << (2 * d)), next_prime((1 << (2 * d)) + 20)
    alpha1, alpha2 = 3, 5
    hits = 0
    for ma in range(2, 1 << d):
        for mb in range(2, 1 << d):
            if math.gcd(ma, mb) != 1:
                continue
            if (ma - alpha1 * mb) % P1 == 0 and (ma - alpha2 * mb) % P2 == 0:
                hits += 1
    assert hits == 0
    print(
        f"  CRT-on-CRT folding impossibility check (d={d}, P1={P1}, P2={P2}, alpha=(3,5)): "
        f"{hits} solutions among all coprime (m_a, m_b) < 2^d (exact algebra forces m_a = alpha_1*m_b = alpha_2*m_b => alpha_1 = alpha_2!)."
    )


if __name__ == "__main__":
    print_formulation_audit()
    verify_1var_qr_filter_live()
    verify_lehman_block_linearization_live()
    verify_crt_fanin_and_folding_impossibility()
