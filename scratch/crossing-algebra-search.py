# 1. Exact crossing-ratio rho analysis across algebraic families:
#    - Brauer / antisymmetrizer (I = S + (I-S)) for N=2, 3, 4, 8 (exact eigenspace rank when tensored t times!)
#    - Hurwitz / Clifford (N=4, 8) exact eigenspace rank vs simple Lemma-2 count
#    - Heisenberg VOA exact finite-lambda rank sum (c_row + c_col) / (4*lambda) using exact partition numbers p(E)
# 2. Exact non-asymptotic crossover calculation (including piece-enumeration overhead!) for:
#    - 1-level, 2-level, 3-level VOA + Vertex Elimination on our S = 2n Checkerboard K_{A,A} network
#    - Direct comparison against Rudich-Rousseau MulNet (S = 20n..80n, brute force level-0)

import math
import numpy as np

print("=== PART 1: EXACT EIGENSPACE CROSSING RATIO rho OF TENSOR-POWER IDENTITIES ===")

# For ANY decomposition I = P_row + P_col where P_row, P_col commute in BOTH row and column bases
# with common eigenspaces of dimensions (d1, d2) where d1 + d2 = N^2:
#   Wait: check the 1-bit Brauer identity on N = 2 (and general N!):
#   Row basis (x,y) -> (v,u):
#     Identity = [x=v][y=u] (rank N^2)
#     Swap S   = [x=u][y=v] (eigenvalues +1 on Sym^2 of dim N(N+1)/2, -1 on Alt^2 of dim N(N-1)/2)
#     Let R = (I - S)/2 (projector onto Alt^2: row-rank = N(N-1)/2), C = (I + S)/2?
#     Wait: in COLUMN basis (x,u) -> (y,v):
#       Identity [x=v][y=u] becomes Swap S_col!
#       Swap S [x=u][y=v] becomes Bell projector E = sum |x,x><y,y| (col-rank = 1, eigenvalue N on |Omega>, 0 elsewhere)!
#     Check: I = S + (I - S) has:
#       Row: S has eigenvalues (+1)^{N(N+1)/2}, (-1)^{N(N-1)/2}; I-S has 0^{N(N+1)/2}, 2^{N(N-1)/2}
#       Col: S -> E (eigenvalue N^1, 0^{N^2-1}); I-S -> S_col - E
#     Since E and S_col COMMUTE (S_col |Omega> = +|Omega>!), they are SIMULTANEOUSLY diagonalizable in BOTH bases!

def analyze_brauer_block(N: int):
    # Verify explicitly with numpy for small N!
    M = N * N
    # Row matrices: index (x,y) x (v,u)
    I_row = np.eye(M)
    S_row = np.zeros((M, M))
    for x in range(N):
        for y in range(N):
            # [x=u][y=v] -> (x,y) paired with (v=y, u=x)
            S_row[x * N + y, y * N + x] = 1.0
    R_row = I_row - S_row  # I - S (row rank = N(N-1)/2)
    C_row = S_row          # S     (row rank = N^2)

    # Col matrices: index (x,u) x (y,v)
    # Transform 4-tensor T[x,y,v,u] -> col[x,u, y,v]
    def to_col(T_row):
        T4 = T_row.reshape(N, N, N, N)
        # row is (x,y, v,u); col is (x,u, y,v) => transpose (0, 3, 1, 2)
        return T4.transpose(0, 3, 1, 2).reshape(M, M)

    R_col = to_col(R_row)
    C_col = to_col(C_row)

    # Verify exact commutation in both bases
    assert np.allclose(R_row @ C_row, C_row @ R_row)
    assert np.allclose(R_col @ C_col, C_col @ R_col)

    r_R = np.linalg.matrix_rank(R_row)
    c_R = np.linalg.matrix_rank(R_col)
    r_C = np.linalg.matrix_rank(C_row)
    c_C = np.linalg.matrix_rank(C_col)

    # For tensor power (R + T*C)^{otimes t}, piece A_k = coeff of T^k:
    #   Row eigenvalues of R, C on common eigenbasis:
    #     On Sym^2 (dim d_sym = N(N+1)/2): R=0, C=1 => R + T*C = T (contributes only when z=0, i.e., all t copies take C!)
    #     On Alt^2 (dim d_alt = N(N-1)/2): R=2, C=-1 => R + T*C = 2 - T (nonzero for ALL powers of T!)
    #   Wait: in row basis, for A_k (coeff of T^k), a basis vector with j copies in Sym^2 and (t-j) in Alt^2
    #   gets T^j * (2-T)^(t-j), which has nonzero coeff of T^k iff j <= k!
    #   So row_rank(A_k) = sum_{j=0}^k C(t, j) * d_sym^j * d_alt^(t-j) !
    #   In col basis:
    #     On |Omega> (dim 1): C_col = N, R_col = 1 - N => R_col + T*C_col = (1-N) + N*T (nonzero for 0 and 1!)
    #     On Sym^2 \ |Omega> (dim N(N+1)/2 - 1): C_col = 0, R_col = 1 => R_col + T*C_col = 1 (only power 0!)
    #     On Alt^2 (dim N(N-1)/2): C_col = 0, R_col = -1 => R_col + T*C_col = -1 (only power 0!)
    #   So in col basis, (N^2 - 1) eigenvectors have T^0 ONLY, and 1 eigenvector has (1-N) + N*T!
    #   Hence col_rank(A_k) = sum_{j=k}^t C(t, j) * 1^j * (N^2 - 1)^(t-j) ! (Wait: need j >= k copies in |Omega>!)
    #   CHECK THAT FORMULA NUMERICALLY AT t=2 for N=2!
    d_sym = N * (N + 1) // 2
    d_alt = N * (N - 1) // 2
    lam = math.log2(N)

    # Optimize worst-case alpha = k/t in [0, 1] as t -> inf:
    #   (1/t) log2 row_rank(A_{alpha*t}) = max_{x <= alpha} [ H(x) + x*log2(d_sym) + (1-x)*log2(d_alt) ]
    #   (1/t) log2 col_rank(A_{alpha*t}) = max_{y >= alpha} [ H(y) + (1-y)*log2(N^2 - 1) ]
    def H(p):
        if p <= 0 or p >= 1:
            return 0.0
        return -p * math.log2(p) - (1 - p) * math.log2(1 - p)

    xs = np.linspace(0, 1, 2001)
    f_row = np.array([H(x) + x * math.log2(d_sym) + (1 - x) * math.log2(d_alt) for x in xs])
    f_col = np.array([H(y) + (1 - y) * math.log2(M - 1) for y in xs])

    # Prefix max of f_row, suffix max of f_col
    pref_row = np.maximum.accumulate(f_row)
    suff_col = np.maximum.accumulate(f_col[::-1])[::-1]
    rho_curve = (pref_row + suff_col) / (4 * lam)
    worst_idx = int(np.argmax(rho_curve))
    worst_rho = rho_curve[worst_idx]
    worst_alpha = xs[worst_idx]

    print(
        f"Brauer N={N:2d} (lam={lam:.3f}b): R(row={r_R:2d}, col={c_R:2d}), C(row={r_C:2d}, col={c_C:2d}) | "
        f"asymptotic tensor-power rho = {worst_rho:.5f} (at k/t={worst_alpha:.3f})"
    )

for N in [2, 3, 4, 8, 16]:
    analyze_brauer_block(N)

# Compare Hurwitz-Radon (N=4, 8) eigenspace formula from eth-paper Appendix H p.47
for N in [4, 8]:
    lam = math.log2(N)
    # Row eigenspaces: dim N (R=N, C=2-N) and dim N^2-N (R=0, C=2)
    # Same in col basis with R <-> C! Worst case at k/t = 0.5: log2(N*(N^2-N) * 4) / (4*lam)?
    # Exact: max_{x<=0.5} H(x) + x*log2(N^2-N) + (1-x)*log2(N), doubled for row+col
    xs = np.linspace(0, 1, 2001)
    def H(p): return 0.0 if p <= 0 or p >= 1 else -p*math.log2(p) - (1-p)*math.log2(1-p)
    f = np.array([H(x) + x*math.log2(N*N - N) + (1-x)*math.log2(N) for x in xs])
    pref = np.maximum.accumulate(f)
    suff = pref[::-1]
    worst_rho = float(np.max((pref + suff) / (4 * lam)))
    print(f"Hurwitz N={N:2d} (eigenspace rank, Appendix H): asymptotic rho = {worst_rho:.5f}")

# Exact finite-lambda Heisenberg VOA rho using exact partition numbers p(E)
print("\n=== PART 2: EXACT FINITE-lambda HEISENBERG VOA CROSSING RATIO (EXACT p(E)) ===")
def partition_table(max_e: int):
    p = [0] * (max_e + 1)
    p[0] = 1
    for k in range(1, max_e + 1):
        for n in range(k, max_e + 1):
            p[n] += p[n - k]
    return p

P_TAB = partition_table(8000)
# Prefix sums S_p[n] = sum_{k=0}^n p(k)
S_P = [0] * (len(P_TAB) + 1)
for i, v in enumerate(P_TAB):
    S_P[i + 1] = S_P[i] + v

for lam in [4, 8, 12, 16, 24, 32, 48, 64, 96, 128]:
    # Find smallest h with p(h) >= 2^lam
    target = 1 << lam
    h = 0
    while P_TAB[h] < target:
        h += 1
    # Exact R_row(s) = sum_{i=0}^{2h} p(s+i), R_col(s) = sum_{i=0}^{2h} p(2h-s-i), s in [-2h, 2h]
    max_sum = 0.0
    worst_s = 0
    for s in range(-2 * h, 2 * h + 1):
        lo_r = max(0, s)
        hi_r = s + 2 * h
        r_row = S_P[hi_r + 1] - S_P[lo_r] if hi_r >= 0 else 1
        lo_c = max(0, -s)
        hi_c = 2 * h - s
        r_col = S_P[hi_c + 1] - S_P[lo_c] if hi_c >= 0 else 1
        c_row = math.log2(max(1, r_row))
        c_col = math.log2(max(1, r_col))
        if c_row + c_col > max_sum:
            max_sum = c_row + c_col
            worst_s = s
    rho_exact = max_sum / (4 * lam)
    pieces = 4 * h + 1
    print(
        f"lambda={lam:3d}b: h={h:4d}, pieces={pieces:5d} ({math.log2(pieces):5.2f}b) | "
        f"worst (c_row+c_col)/(4*lam) = {rho_exact:.5f} (asymptotic 0.70711, s={worst_s})"
    )

print("\n=== PART 3: HONEST NON-ASYMPTOTIC CROSSOVER AUDIT (INCLUDING iota PIECE ENUMERATION!) ===")
# On a g x g checkerboard grid of K_{A,A} (A = g^2/2, S = 2n), how many active crossing rectangles?
# Each rectangle has (a<a', j<j') with (a+j) != (a'+j') mod 2 => HALF of C(g,2)^2 rectangles!
# R_active = (1/2) * (g*(g-1)/2)^2 = g^2*(g-1)^2 / 8.
# Each active edge has width lambda = S / A^2 = 2n / (g^4/4) = 8n / g^4.
# Piece enumeration factor per level = (pieces(lambda))^(R_active) = 2^(R_active * log2(pieces(lambda))).
# Wait: for Octonions, pieces = lambda/3 + 1; for VOA, pieces = 4*h(lambda) + 1 ~ O(lambda^2).
# Check exact bit overhead per bit of S: (R_active * log2(pieces)) / S = ((g-1)^2 / (4*g^2)) * (log2(pieces) / lambda)!
print("  g | A=g^2/2 | R_act  | lam (at n=10^6) | VOA piece-overhead/S | 1-lvl VOA+VE total/S (incl. pieces!)")
for g in [4, 6, 8, 10, 12, 16, 20]:
    A = g * g // 2
    R_act = g * g * (g - 1) * (g - 1) // 8
    n_test = 1_000_000
    S = 2 * n_test
    lam = S / (A * A)
    # Approximate VOA pieces = 4 * (lam / 3.7)^2 + 1 (since c_HR = pi*sqrt(2/3)/ln2 = 3.7008)
    c_hr = math.pi * math.sqrt(2 / 3) / math.log(2)
    h_approx = (lam / c_hr) ** 2
    log2_pieces = math.log2(4 * h_approx + 1)
    piece_overhead_ratio = (R_act * log2_pieces) / S
    # Exact VE on K_g
    max_step = max(t * (g - t) + (t - 1) for t in range(1, g))
    e0_ve = max_step / (g * (g - 1) / 2)
    s_prime_ratio = (math.sqrt(0.5) * (g - 1) + 1) / (g + 1)
    e1_ve = max(e0_ve * s_prime_ratio, 2 / g) + piece_overhead_ratio
    print(
        f"{g:3d} | {A:7d} | {R_act:6d} | {lam:15.1f} | {piece_overhead_ratio:20.5f} | {e1_ve:12.5f} (need S/n < {0.5/e1_ve:.4f})"
    )

print("\n=== PART 4: EXACT 3-LEVEL CROSSOVER ESTIMATE (CHECKERBOARD S=2n + VE vs MulNet S=80n + BF) ===")
# Compare exact recursion levels and minimum bit-length n under Theorem A's node growth K_{l+1} ~ g_l^2
# vs optimistic direct-grid growth (no Hoeffding blowup, g_l = K_l):
for label, rho, c_net, e0 in [
    ("Rudich-Rousseau MulNet (S=80n) + BF", math.sqrt(0.5), 80.0, 1.0),
    ("Rudich-Rousseau MulNet (S=20n) + BF", math.sqrt(0.5), 20.0, 1.0),
    ("Checkerboard K_{A,A} (S=2n) + VE (VOA)", math.sqrt(0.5), 2.0, 0.5),
    ("Checkerboard K_{A,A} (S=2n) + VE (Oct)", 11.0 / 12.0, 2.0, 0.5),
]:
    l = 0
    # Be conservative: allow 1.08x finite-g / finite-lambda slack
    while 1.08 * e0 * (rho ** l) * c_net >= 0.50:
        l += 1
    exp_final = e0 * (rho ** l) * c_net
    # Direct grid K_0 = 12 (so e0_VE = 0.62 -> or K_0 = 20 => e0_VE = 0.57), K_{j+1} = K_j^2
    # Wait: with K_0 = 16, K_l = 16^(2^l) = 2^(4 * 2^l). Need S = 2n >= K_l^2 * 64 (so lambda >= 64b)
    log2_Kl_direct = 4 * (2 ** l)
    log2_n_direct = 2 * log2_Kl_direct + 6
    # Theorem A balancing (eth-paper.pdf eq 40): log2(K_l) ~ 60 * 2^l - 6l - 42, log2(n) ~ 9 * log2(K_l)
    log2_Kl_thmA = 60 * (2 ** l) - 6 * l - 42
    log2_n_thmA = 9 * log2_Kl_thmA
    print(
        f"{label:40s} | l={l:2d} (exp={exp_final:.3f}n) | "
        f"direct-grid min n ~ 2^{log2_n_direct:6d} | Thm-A min n ~ 2^{log2_n_thmA:8d}"
    )
