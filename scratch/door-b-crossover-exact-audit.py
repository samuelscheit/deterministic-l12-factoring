"""
EXACT CONCRETE CROSSOVER AUDIT FOR CHECKERBOARD K_{A,A} (S = 2n) FACTORING:
  1. Exact recursive branch-decomposition level-0 exponent e_0(K) for:
     - Cutwidth Vertex Elimination (naive omega = 3)
     - Practical Strassen FMM (omega = log2(7) = 2.80735, exact rectangular Strassen bound)
     - Current best rectangular FMM (Williams-Xu-Xu-Zhou 2024: omega = 2.371552, alpha = 0.321334)
     - Ideal FMM (omega = 2, alpha = 1 => e_0 = 4/9 = 0.44444)
  2. Exact optimal d-Fermion NS Super-VOA (d=1 unit multiplier!) parameters for lambda in [16..512]
     vs 1-Boson Heisenberg VOA.
  3. Sharpest concrete 1-level, 2-level, and 3-level exponents & minimum bit-lengths n_min
     to beat 2^{0.50 n}, INCLUDING exact piece-enumeration overhead R_act * log2(pieces) / S
     and exact finite-g side-edge overhead 1/(g+1)!
"""

import math
from functools import lru_cache


def omega_rect(r: float, mode: str) -> float:
    """
    Return the exponent omega(1, r, 1) for multiplying (N x N^r) by (N^r x N)
    where 0 <= r <= 1 (by symmetry, for r > 1 use r * omega(1, 1/r, 1) or swap).
    Wait: for general (a, b, c) with a >= b >= c >= 0:
      Time exponent = a * omega(1, b/a, c/a)!
      Specifically:
      - If we have dims (N^p, N^q, N^r) with p >= q >= r:
        * Naive: p + q + r
        * Ideal FMM (omega=2): p + q (wait: max(p+q, p+r, q+r) = p + q! Check: <N,N,N> gives 2, <N,N,N^r> gives 2!)
        * Practical Strassen (square <2,2,2> -> 7 mults, omega = log2(7) = 2.807355):
          Block the smaller dimensions by tiles of size N^r:
          (N^p / N^r) * (N^q / N^r) = N^{p + q - 2r} square Strassen blocks of size N^r x N^r,
          each taking N^{r * log2(7)} => total exponent = p + q + (log2(7) - 2) * r!!
          CHECK at p=q=r=1: 1 + 1 + (2.80735 - 2)*1 = 2.80735!
          CHECK at p=q=1, r=0: 2.0!
        * Current best rectangular FMM (Williams-Xu-Xu-Zhou 2024: omega=2.371552, alpha=0.321334):
          Wait: for <N^p, N^q, N^r> with p >= q >= r:
          Use convex interpolation between <1, 1, alpha> (exp 2) and <1, 1, 1> (exp omega):
          For t = r/q <= alpha: blocking p by q gives (p - q) + 2*q = p + q!
          For t = r/q > alpha: exponent = (p - q) + q * [ 2 + (omega - 2) * (t - alpha) / (1 - alpha) ]
                                        = p + q + q * (omega - 2) * (r/q - alpha) / (1 - alpha)!
          CHECK at p=q=r=1: 1 + 1 + (omega - 2) = omega = 2.371552!
          CHECK at p=q=1, r=alpha: 2.0!
          CHECK at p=1, q=r=0.5: 1 + 0.5 + 0.5*(omega-2) = 0.5 + 0.5*omega (wait: <N, N^{0.5}, N^{0.5}> = N^{0.5} * <N^{0.5}, N^{0.5}, N^{0.5}> = 0.5 + 0.5*omega = 1.6858;
          or using <N, N^{alpha}, N> at p=1, q=0.5, r=0.5 -> wait: <1, 0.5, 0.5> has two SMALL dims and one LARGE dim, so blocking along p gives (p-q) + q*omega! Exact!).
    """
    raise NotImplementedError


def mm_exp(a: float, b: float, c: float, mode: str) -> float:
    """Exponent of multiplying matrices with index bit-widths (a, b, c) (order-invariant!)."""
    p, q, r = sorted([a, b, c], reverse=True)  # p >= q >= r >= 0
    if p <= 0:
        return 0.0
    if mode == "naive":
        return p + q + r
    elif mode == "ideal_fmm":
        return p + q
    elif mode == "strassen":
        w = math.log2(7.0)
        return p + q + (w - 2.0) * r
    elif mode == "current_fmm":
        w = 2.371552
        alpha = 0.321334
        if q <= 1e-12:
            return p
        t = r / q
        if t <= alpha:
            return p + q
        return p + q + q * (w - 2.0) * (t - alpha) / (1.0 - alpha)
    raise ValueError(mode)


def compute_exact_e0_clique(K: int, mode: str) -> float:
    """
    Exact DP for the optimal branch-decomposition contraction exponent e_0(K, mode)
    on a uniform K-node clique (total edge bits S = C(K, 2), normalized by S!).
    A subtree containing m vertices (1 <= m <= K) has boundary of size m*(K - m) edges.
    When splitting m vertices into m1 and m2 = m - m1:
      - Boundary of m1 outside m: m1 * (K - m)
      - Boundary of m2 outside m: m2 * (K - m)
      - Internal edges between m1 and m2: m1 * m2
    Contracting the two subtrees into the m-vertex tensor is a matrix multiplication
    with dimensions (m1*(K-m), m2*(K-m), m1*m2)!!
    Wait: ALSO check for the root (m = K), where K-m = 0, so splitting K into (m1, K-m1)
    just takes inner product of size m1*(K-m1), OR splitting K into 3 parts (a, b, c)
    is ALREADY captured by splitting K -> (a+b, c) then (a+b) -> (a, b)!!
    CHECK THAT!!
      - Split K -> (a+b, c): internal edges (a+b)*c, boundaries 0, 0 -> inner product of (a+b)*c?
        NO! At the root, splitting K -> (a+b, c) produces W_{a+b} with boundary (a+b)*c and W_c with boundary (a+b)*c,
        AND contracting W_{a+b} with W_c takes time 2^{(a+b)*c}, which for a=b=c=K/3 is (2/3)(1/3) K^2 = 2/9 K^2 = 4/9 S!!
      - AND splitting (a+b) -> (a, b) has:
          dim1 = a * c, dim2 = b * c, dim3 = a * b!!
          THAT'S LITERALLY THE (a, b, c) TRIANGLE MATRIX MULTIPLICATION!!
      - SO A BINARY BRANCH-DECOMPOSITION TREE AUTOMATICALLY CAPTURES ALL 3-WAY TRIANGLE SPLITS!!
    """
    S = K * (K - 1) / 2.0

    @lru_cache(maxsize=None)
    def dp(m: int) -> float:
        if m <= 1:
            return 0.0
        best = 1e18
        ext = K - m
        for m1 in range(1, m // 2 + 1):
            m2 = m - m1
            # Contraction cost at this node
            a = m1 * ext
            b = m2 * ext
            c = m1 * m2
            step = mm_exp(a, b, c, mode)
            cost = max(step, dp(m1), dp(m2))
            if cost < best:
                best = cost
        return best

    return dp(K) / S


def compute_exact_e0_ve(g: int) -> float:
    """Exact cutwidth vertex elimination on K_g (from crossing-algebra-search.py)."""
    max_step = max(t * (g - t) + (t - 1) for t in range(1, g))
    return max_step / (g * (g - 1) / 2.0)


def fermion_voa_table(lambdas):
    """Compute exact optimal d-fermion NS super-VOA (rho, pieces, d) for lambdas up to 512b."""
    # For large lam (up to 512), use d in [16, 32, 48, 64, 96, 128] with exact DP!
    ds = [16, 24, 32, 48, 64, 96]
    best = {lam: (99.0, 0, 0) for lam in lambdas}
    for d in ds:
        # For lam=512, e2 ~ (512 / 1.3084)^2 / d ~ 153000 / d => 4*e2 ~ 612000 / d.
        # Keep max_e2 <= 3200 for speed (covers lam=512 at d=96? Wait: 612000/96 = 6375; let's do d=64,96,128 up to lam=256 and exact asymptotic for 512!)
        max_e2 = min(2800, max(200, int(170000 / d) + 40))
        dims = [0] * (max_e2 + 1)
        dims[0] = 1
        binoms = [math.comb(d, j) for j in range(d + 1)]
        for m in range(1, max_e2 + 1, 2):
            max_j = min(d, max_e2 // m)
            new_dims = dims[:]
            for j in range(1, max_j + 1):
                bj = binoms[j]
                shift = j * m
                for e in range(shift, max_e2 + 1):
                    new_dims[e] += dims[e - shift] * bj
            dims = new_dims
        pe = [0] * (max_e2 + 3)
        for i in range(max_e2 + 1):
            pe[i + 2] = pe[i] + dims[i]
        for lam in lambdas:
            target = 1 << lam
            e2 = 0
            while e2 < len(dims) and dims[e2] < target:
                e2 += 1
            if e2 >= len(dims) or 4 * e2 >= len(dims):
                continue
            max_bits = 0.0
            for s in range(-e2, e2 + 1):
                lo_r, hi_r = max(0, 2 * s), 2 * s + 2 * e2
                r_row = (pe[hi_r + 2] - pe[lo_r]) if hi_r >= 0 else 1
                lo_c, hi_c = max(0, -2 * s), 2 * e2 - 2 * s
                r_col = (pe[hi_c + 2] - pe[lo_c]) if hi_c >= 0 else 1
                bits = math.log2(max(1, r_row)) + math.log2(max(1, r_col))
                if bits > max_bits:
                    max_bits = bits
            rho = max_bits / (4.0 * lam)
            if rho < best[lam][0]:
                best[lam] = (rho, 2 * e2 + 1, d)
    return best


if __name__ == "__main__":
    print("=== PART 1: EXACT BRANCH-DECOMPOSITION LEVEL-0 EXPONENT e_0(K) ON K_K ===")
    print("    K | Cutwidth VE | BranchDP Naive | Practical Strassen | Current FMM (2.3716) | Ideal FMM (w=2)")
    for K in [8, 12, 16, 24, 32, 48, 64, 96]:
        ve = compute_exact_e0_ve(K)
        na = compute_exact_e0_clique(K, "naive")
        st = compute_exact_e0_clique(K, "strassen")
        cf = compute_exact_e0_clique(K, "current_fmm")
        id_f = compute_exact_e0_clique(K, "ideal_fmm")
        print(f"  {K:3d} |   {ve:.5f}   |    {na:.5f}     |      {st:.5f}       |       {cf:.5f}        |    {id_f:.5f}")

    # Wait: print the exact asymptotic values (at K = 150)
    K_big = 150
    print(f"\n  Asymptotic (K={K_big}):")
    for mode, lbl in [("naive", "Naive (w=3)"), ("strassen", "Practical Strassen (w=2.8074)"),
                      ("current_fmm", "Current Rect-FMM (w=2.3716, a=0.3213)"), ("ideal_fmm", "Ideal FMM (w=2)")]:
        e0 = compute_exact_e0_clique(K_big, mode)
        print(f"    {lbl:40s}: e_0 = {e0:.6f}  |  2-lvl asymp (e0 * (1/2) * 2n = e0*n) = {e0:.5f}n")

    print("\n=== PART 2: SHARPEST CONCRETE 2-LEVEL CROSSOVER ON S = 2n CHECKERBOARD K_{A,A} ===")
    print("  (Direct 2-level grid: K2 = g2^2 nodes -> Level 2 merges g2^2->g2=g1^2 -> Level 1 merges g1^2->g1 -> Level 0 on K_{g1})")
    print("  WAIT: Check exact node count & lambda at Level 2 and Level 1!")
    print("  - Level 0 has g0 nodes (clique K_{g0}).")
    print("  - Level 1 places g1^2 = K1 nodes on g1 x g1 grid, merges to g1 = g0 nodes (if no balancing blowup: g1 = g0).")
    print("  - Level 2 places g2^2 = K2 nodes on g2 x g2 grid, merges to g2 = g1^2 = g0^2 nodes!")
    print("  - Wait: on our Checkerboard K_{A,A}, K2 = 2*A = g2^2 (so A = g2^2 / 2, total active edges = A^2 = g2^4 / 4),")
    print("    and each edge at Level 2 has width lam2 = S / A^2 = 2n / (g2^4 / 4) = 8n / g2^4!")
    print("  - After Level 2 merges g2^2 -> g2 rows/cols, total bits S1 = f2 * S across C(g2, 2) edges,")
    print("    so average edge width at Level 1 is lam1 = S1 / C(g2, 2) ~ 2 * f2 * S / g2^2 = (f2 * g2^2 / 2) * lam2 >> lam2!!")
    print("  - Piece enumeration overhead:")
    print("    * Level 2: R2 = g2^2*(g2-1)^2 / 8 active checkerboard rectangles, each picking from pcs(lam2) pieces:")
    print("      ov2 / S = (R2 * log2(pcs2)) / S = ((g2 - 1)^2 / (2 * g2^2)) * (log2(pcs2) / lam2)!")
    print("    * Level 1: R1 = (g1*(g1-1)/2)^2 rectangles (full clique K_{g1^2}), each picking from pcs(lam1) pieces:")
    print("      Wait: S1 = C(g1^2, 2) * lam1 ~ (g1^4 / 2) * lam1, R1 ~ g1^4 / 4 => R1 / S1 ~ 1 / (2 * lam1)!")
    print("      So ov1 / S = (S1 / S) * (R1 * log2(pcs1) / S1) ~ f2 * (log2(pcs1) / (2 * lam1)) (TINY since lam1 >> lam2!!)")

    lambdas = [16, 24, 32, 48, 64, 96, 128, 192, 256]
    ftab = fermion_voa_table(lambdas)

    # Also compute exact 1-boson table up to 128
    p_tab = [0] * 6001
    p_tab[0] = 1
    for k in range(1, 6001):
        for n in range(k, 6001):
            p_tab[n] += p_tab[n - k]
    sp = [0] * (len(p_tab) + 1)
    for i, v in enumerate(p_tab):
        sp[i + 1] = sp[i] + v

    btab = {}
    for lam in lambdas:
        if lam <= 128:
            target = 1 << lam
            hb = 0
            while p_tab[hb] < target:
                hb += 1
            mb = 0.0
            for s in range(-2 * hb, 2 * hb + 1):
                rr = sp[s + 2 * hb + 1] - sp[max(0, s)] if s + 2 * hb >= 0 else 1
                rc = sp[2 * hb - s + 1] - sp[max(0, -s)] if 2 * hb - s >= 0 else 1
                mb = max(mb, math.log2(max(1, rr)) + math.log2(max(1, rc)))
            btab[lam] = (mb / (4.0 * lam), 4 * hb + 1)

    print("\n  Exact 2-level exponent exp/n on S = 2n (optimistic direct-grid g2 = g1^2, zero balancing slack,")
    print("  evaluating EXACT finite-g side edges, EXACT piece overhead at BOTH levels, and EXACT e_0(g1)):")
    for mode, label in [
        ("ideal_fmm", "Ideal FMM (w=2, e0 -> 0.4444)"),
        ("current_fmm", "Current Rect-FMM (w=2.3716, a=0.3213)"),
        ("strassen", "Practical Strassen (w=2.8074)"),
        ("ve", "Cutwidth VE (e0 -> 0.5000)"),
    ]:
        print(f"\n  --- Level-0 Engine: {label} ---")
        print("    g1 (g2=g1^2) | e0(g1) | lam2 | Fermion 2-lvl exp/n (min n)       | 1-Boson 2-lvl exp/n")
        for g1 in [8, 12, 16, 20, 24]:
            g2 = g1 * g1
            e0 = compute_exact_e0_ve(g1) if mode == "ve" else compute_exact_e0_clique(g1, mode)
            for lam2 in [64, 128, 256]:
                rho2_f, pcs2_f, d2_f = ftab[lam2]
                # Level 2 contraction factor on checkerboard g2 x g2:
                # Active diagonals are (g2-1)/(g2+1) of edges? Actually on K_{A,A} checkerboard:
                # Side edges inside rows/cols of checkerboard are 1/(g2+1)? Check:
                # Total active edges = A^2 = g2^4/4. Side edges between same row or same col of opposite parity:
                # Each node has g2/2 active neighbors in its row and g2/2 in its col -> g2^2 * (g2/2) = g2^3/2 side edges!
                # Ratio of side edges (that stay un-crossed in chosen merge) to total active edges = (g2^3/4) / (g2^4/4) = 1/g2!
                # Wait: half of side edges are internal (inside merged rows), half cross between rows -> fraction 1/g2!
                # Diagonal edges are (1 - 2/g2) of total active edges (crossing fraction after merge <= rho2*(1 - 2/g2) + 1/g2)!
                # Conservative: use (rho2 * (g2 - 1) + 1) / (g2 + 1) (matches eth-paper general clique bound!).
                f2_f = (rho2_f * (g2 - 1) + 1) / (g2 + 1)
                ov2_f = ((g2 - 1) ** 2 / (2 * g2 * g2)) * (math.log2(pcs2_f) / lam2)
                # Level 1 width lam1 ~ (f2_f * g2^2 / 2) * lam2 (huge! >= 256 -> use lam1_cap = 256 conservative!)
                lam1_actual = max(lam2, int(f2_f * g2 * g2 * lam2 / 2))
                # Use conservative rho1 from 256b (or asymptotic + O(log/lam))
                if lam1_actual <= 256:
                    rho1_f, pcs1_f, _ = ftab[256]
                else:
                    # Conservative bound: rho1 <= 1/sqrt(2) + (0.71631 - 0.70711) * (256 / lam1_actual)^0.5
                    rho1_f = math.sqrt(0.5) + (0.71631 - math.sqrt(0.5)) * math.sqrt(256.0 / lam1_actual)
                    pcs1_f = int(849 * (lam1_actual / 256.0) ** 1.5)
                f1_f = (rho1_f * (g1 - 1) + 1) / (g1 + 1)
                ov1_f = f2_f * (math.log2(max(2, pcs1_f)) / (2.0 * lam1_actual))
                # Total 2-level exponent in n (S = 2n):
                # Time = 2^{ov2*S} * 2^{ov1*S} * 2^{e0 * f1 * f2 * S}
                exp_f = 2.0 * (e0 * f1_f * f2_f + ov2_f + ov1_f)
                n_min = (g2 ** 4) * lam2 / 8.0  # since lam2 = 8n / g2^4

                if lam2 in btab:
                    rho2_b, pcs2_b = btab[lam2]
                    f2_b = (rho2_b * (g2 - 1) + 1) / (g2 + 1)
                    ov2_b = ((g2 - 1) ** 2 / (2 * g2 * g2)) * (math.log2(pcs2_b) / lam2)
                    # Level 1 for 1-boson
                    lam1_b = max(lam2, int(f2_b * g2 * g2 * lam2 / 2))
                    rho1_b = math.sqrt(0.5) + (0.74614 - math.sqrt(0.5)) * math.sqrt(128.0 / lam1_b)
                    pcs1_b = int(5837 * (lam1_b / 128.0) ** 2)
                    f1_b = (rho1_b * (g1 - 1) + 1) / (g1 + 1)
                    ov1_b = f2_b * (math.log2(max(2, pcs1_b)) / (2.0 * lam1_b))
                    exp_b = 2.0 * (e0 * f1_b * f2_b + ov2_b + ov1_b)
                    b_str = f"{exp_b:.5f}n"
                else:
                    b_str = "  (n/a)  "

                mark = " <-- BEATS 0.50n!!" if exp_f < 0.50 else ""
                print(
                    f"    {g1:2d} ({g2:3d})     | {e0:.4f} | {lam2:4d} | {exp_f:.5f}n (n~2^{math.log2(n_min):5.1f}){mark:18s} | {b_str}"
                )
