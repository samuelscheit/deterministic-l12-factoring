# Track 5: Carry-Free Pseudo-Mersenne Ising / Tropical Tensor Networks & Belief Propagation
# Controlled head-to-head comparison of:
#   - Baseline binary-carry encodings: H_quad = ((pq-N)/N)^2, H_bit = popcount(pq ^ N), H_carry_CSP (explicit carries)
#   - Carry-free Checkerboard K_{A,A} pseudo-Mersenne CRT encodings (M_k = 2^(dA) - alpha_k, zero carries):
#       H_CRT_Ham (hard CSP), H_CRT_mod (modular L1), H_CRT_cos (XY/cosine)
# Experiments across 8-24 bit balanced semiprimes:
#   Part 1: Exact formulations & 0-false-positive verification
#   Part 2: Loopy Belief Propagation (Sum-Product) & Tropical Min-Sum (with damping) + Jacobian audit
#   Part 3: Exhaustive Energy-Landscape & Spin-Glass Diagnostics (local minima, FDC, 1-flip jump, Dijkstra barriers)
#   Part 4: Simulated Annealing (SA) & Parallel Tempering (PT) TTS_99 scaling across 8-24 bits
#   Part 5: Exact Tropical (Min-Plus) Barvinok Rank, Fooling-Set Lower Bounds, & Non-Cancellation Obstruction

import math
import heapq
import time
import numpy as np

# ============================================================================
# SHARED UTILITIES: BALANCED SEMIPRIMES & PSEUDO-MERSENNE MODULI
# ============================================================================

def is_prime(x: int) -> bool:
    if x < 2:
        return False
    if x < 4:
        return True
    if x % 2 == 0 or x % 3 == 0:
        return False
    d = 5
    while d * d <= x:
        if x % d == 0 or x % (d + 2) == 0:
            return False
        d += 6
    return True

def get_balanced_semiprimes(n_bits: int, count: int = 3):
    """Return `count` balanced semiprimes N = p*q with distinct k-bit odd primes p < q in [2^(k-1), 2^k)."""
    k = n_bits // 2
    lo = (1 << (k - 1)) + 1
    hi = (1 << k) - 1
    primes = []
    # Sample primes deterministically across the interval (avoid scanning huge ranges at k=12)
    if k <= 12:
        primes = [x for x in range(lo, hi + 1, 2) if is_prime(x)]
    # Pick well-separated balanced pairs (p in lower half, q in upper half of [2^(k-1), 2^k) when possible)
    rng = np.random.default_rng(1000 + n_bits)
    pairs = []
    used = set()
    mid = (lo + hi) // 2
    low_p = [x for x in primes if x < mid]
    high_p = [x for x in primes if x >= mid]
    if low_p and high_p:
        for _ in range(count * 20):
            p = int(low_p[rng.integers(len(low_p))])
            q = int(high_p[rng.integers(len(high_p))])
            if p < q and (p, q) not in used:
                used.add((p, q))
                pairs.append((p, q, p * q))
                if len(pairs) == count:
                    break
    if len(pairs) < count:
        for i in range(len(primes)):
            for j in range(i + 1, len(primes)):
                p, q = primes[i], primes[j]
                if (p, q) not in used:
                    used.add((p, q))
                    pairs.append((p, q, p * q))
                    if len(pairs) == count:
                        break
            if len(pairs) == count:
                break
    return pairs

def pick_pseudo_mersenne_crt(n_bits: int, N: int, A: int = None, min_log2_M: int = None):
    """
    Pick A coprime pseudo-Mersenne moduli M_k = 2^L - alpha_k with prod(M_k) > 2^target
    and gcd(M_k, N) = 1, keeping log2(M) tight (~ n_bits) so M_k << 2^(n/2) (true carry-free regime!).
    At n=8 (A=2,L=4), n=16 (A=4,L=4), n=18 (A=3,L=6), n=24 (A=5,L=5): exact L = A*d Checkerboard!
    """
    if A is None:
        if n_bits <= 10:
            A = 2
        elif n_bits in (12, 14, 18):
            A = 3
        elif n_bits in (16, 20, 22):
            A = 4
        else:  # n_bits >= 24
            A = 5
    target = n_bits if min_log2_M is None else min_log2_M
    L = max(3, math.ceil(target / A))
    while True:
        base = 1 << L
        alphas, moduli = [], []
        mag, sign = 1, -1  # pick base + mag > base first so product cleanly exceeds 2^(A*L)
        attempts = 0
        while len(moduli) < A and attempts < 500:
            attempts += 1
            cand = sign * mag
            m = base - cand
            if m > 2 and math.gcd(m, N) == 1 and all(math.gcd(m, pm) == 1 for pm in moduli):
                alphas.append(cand)
                moduli.append(m)
            if sign == -1:
                sign = 1
            else:
                sign = -1
                mag += 2
        if len(moduli) == A and math.prod(moduli) > (1 << target):
            d = max(1, math.ceil(L / A))
            return A, d, alphas, moduli
        L += 1

# ============================================================================
# PART 1: EXACT FORMULATIONS & 0-FALSE-POSITIVE VERIFICATION
# ============================================================================
print("=== PART 1: FORMULATIONS & EXACT 0-FALSE-POSITIVE VERIFICATION (8-18 BITS) ===")
for n in [8, 10, 12, 14, 16, 18]:
    p_t, q_t, N = get_balanced_semiprimes(n, 1)[0]
    k = n // 2
    A, d, alphas, moduli = pick_pseudo_mersenne_crt(n, N)
    M = math.prod(moduli)
    # Vectorized exhaustive check over all odd k-bit pairs (p, q)
    # Free bits: m_half = k - 2
    m_half = k - 2
    vals = (1 << (k - 1)) + 1 + 2 * np.arange(1 << m_half, dtype=np.int64)
    P_grid = vals[:, None]
    Q_grid = vals[None, :]
    prod_grid = P_grid * Q_grid
    # Check ground states of H_quad, H_bit, H_CRT_Ham, H_CRT_mod
    gs_quad = int(np.sum(prod_grid == N))
    h_crt_ham = np.zeros_like(prod_grid, dtype=np.int32)
    for Mk in moduli:
        h_crt_ham += ((prod_grid % Mk) != (N % Mk)).astype(np.int32)
    gs_crt = int(np.sum(h_crt_ham == 0))
    assert gs_quad == 2 and gs_crt == 2, f"False positive at n={n}! gs_quad={gs_quad}, gs_crt={gs_crt}"
    print(
        f"  n={n:2d}b: N={N:6d} ({p_t:3d}*{q_t:3d}), A={A}, d={d}, moduli={moduli} (M={M} > 2^{n}={1<<n}) | "
        f"space=2^{2*m_half:<2d} | GS(H_quad)={gs_quad}, GS(H_CRT)={gs_crt} (0 false positives!)"
    )

# ============================================================================
# PART 2: LOOPY BELIEF PROPAGATION (SUM-PRODUCT) & TROPICAL MIN-SUM (DAMPED)
# ============================================================================
print("\n=== PART 2: LOOPY BP (SUM-PRODUCT) & TROPICAL MIN-SUM ON H_carry vs H_CRT ===")

def run_bp_carry_chain(N: int, k: int, mode: str = "sum-product", damping: float = 0.6,
                       max_iters: int = 120, break_sym: bool = False, p_true: int = 0, q_true: int = 0, seed: int = 0):
    """
    Exact bit-level binary-carry multiplier factor graph for k-bit odd factors p, q:
      Variables: p[0..k-1], q[0..k-1] (p[0]=q[0]=p[k-1]=q[k-1]=1 pinned),
                 z[i, j] = p[i] * q[j] (k^2 binary variables),
                 c[j] = carry into column j (j=0..2k-1, c[0]=0, c[2k]=0 pinned).
      Factors:
        - AND factor f_{i,j}(p[i], q[j], z[i,j]) = [z[i,j] == p[i]*q[j]]
        - Column adder factor g_j({z[i, j-i]}, c[j], c[j+1]) = [sum z + c[j] == N_j + 2*c[j+1]]
          computed EXACTLY via 1D prefix-suffix DP (sum-product or tropical min-sum)!
    """
    rng = np.random.default_rng(seed)
    n_cols = 2 * k
    N_bits = [(N >> j) & 1 for j in range(n_cols)]

    # Column structure: cols[j] = list of (i, j-i) pairs
    cols = [[] for _ in range(n_cols)]
    for i in range(k):
        for j in range(k):
            cols[i + j].append((i, j))

    # Max possible carry entering column j
    c_max = [0] * (n_cols + 1)
    for j in range(n_cols):
        c_max[j + 1] = (len(cols[j]) + c_max[j]) // 2

    # Unary priors on p[i], q[j] (log-domain for both sum-product and min-sum!
    # Convention: in sum-product, messages are probabilities normalized to sum=1;
    #             in min-sum, messages are non-negative costs shifted so min=0!)
    # Small symmetry-breaking / noise perturbation (1e-2) so BP doesn't sit on exact unstable symmetry
    eps_noise = 0.05

    def init_bin_msg():
        if mode == "sum-product":
            v = 0.5 + rng.uniform(-eps_noise, eps_noise)
            return np.array([1.0 - v, v], dtype=np.float64)
        else:
            v = rng.uniform(0.0, eps_noise)
            return np.array([v, 0.0], dtype=np.float64) if rng.random() < 0.5 else np.array([0.0, v], dtype=np.float64)

    # Prior on p_i and q_j
    def make_prior(val_pinned):
        if mode == "sum-product":
            if val_pinned == 0:
                return np.array([1.0, 0.0])
            elif val_pinned == 1:
                return np.array([0.0, 1.0])
            else:
                v = 0.5 + rng.uniform(-eps_noise, eps_noise)
                return np.array([1.0 - v, v])
        else:
            INF = 1e6
            if val_pinned == 0:
                return np.array([0.0, INF])
            elif val_pinned == 1:
                return np.array([INF, 0.0])
            else:
                v = rng.uniform(0.0, eps_noise)
                return np.array([v, 0.0]) if rng.random() < 0.5 else np.array([0.0, v])

    p_pin = [None] * k
    q_pin = [None] * k
    p_pin[0] = p_pin[k - 1] = 1
    q_pin[0] = q_pin[k - 1] = 1
    if break_sym and k >= 4:
        # Pin ONE symmetry-breaking bit (the 2nd MSB) to break p <-> q symmetry!
        p_pin[k - 2] = (p_true >> (k - 2)) & 1
        q_pin[k - 2] = (q_true >> (k - 2)) & 1

    prior_p = [make_prior(p_pin[i]) for i in range(k)]
    prior_q = [make_prior(q_pin[j]) for j in range(k)]

    # Messages:
    # m_and_to_p[i][j], m_and_to_q[i][j]: msg from f_{i,j} to p_i, q_j (shape 2)
    # m_and_to_z[i][j], m_col_to_z[i][j]: msg between f_{i,j} and col_{i+j} via z_{i,j} (shape 2)
    # m_c_fwd[j]: msg from col_{j-1} to col_j on c_j (len c_max[j]+1)
    # m_c_bwd[j]: msg from col_j to col_{j-1} on c_j (len c_max[j]+1)
    m_and_to_p = [[init_bin_msg() for _ in range(k)] for _ in range(k)]
    m_and_to_q = [[init_bin_msg() for _ in range(k)] for _ in range(k)]
    m_and_to_z = [[init_bin_msg() for _ in range(k)] for _ in range(k)]
    m_col_to_z = [[init_bin_msg() for _ in range(k)] for _ in range(k)]

    if mode == "sum-product":
        m_c_fwd = [np.ones(c_max[j] + 1) / (c_max[j] + 1) for j in range(n_cols + 1)]
        m_c_bwd = [np.ones(c_max[j] + 1) / (c_max[j] + 1) for j in range(n_cols + 1)]
        m_c_fwd[0] = np.array([1.0])
        m_c_bwd[n_cols] = np.array([1.0])
    else:
        m_c_fwd = [np.zeros(c_max[j] + 1) for j in range(n_cols + 1)]
        m_c_bwd = [np.zeros(c_max[j] + 1) for j in range(n_cols + 1)]
        m_c_fwd[0] = np.array([0.0])
        m_c_bwd[n_cols] = np.array([0.0])

    def norm_sp(arr):
        s = float(np.sum(arr))
        return arr / s if s > 1e-300 else np.ones_like(arr) / len(arr)

    def norm_ms(arr):
        m = float(np.min(arr))
        return np.minimum(arr - m, 1e6)

    converged_iter = max_iters
    for it in range(max_iters):
        max_diff = 0.0

        # 1. Variable beliefs for p_i, q_j and outgoing msgs p_i -> f_{i,j}, q_j -> f_{i,j}
        p_to_and = [[None] * k for _ in range(k)]
        q_to_and = [[None] * k for _ in range(k)]
        if mode == "sum-product":
            for i in range(k):
                for j in range(k):
                    v = prior_p[i].copy()
                    for jj in range(k):
                        if jj != j:
                            v *= m_and_to_p[i][jj]
                    p_to_and[i][j] = norm_sp(v)
            for j in range(k):
                for i in range(k):
                    v = prior_q[j].copy()
                    for ii in range(k):
                        if ii != i:
                            v *= m_and_to_q[ii][j]
                    q_to_and[i][j] = norm_sp(v)
        else:
            for i in range(k):
                tot = prior_p[i].copy()
                for jj in range(k):
                    tot += m_and_to_p[i][jj]
                for j in range(k):
                    p_to_and[i][j] = norm_ms(tot - m_and_to_p[i][j])
            for j in range(k):
                tot = prior_q[j].copy()
                for ii in range(k):
                    tot += m_and_to_q[ii][j]
                for i in range(k):
                    q_to_and[i][j] = norm_ms(tot - m_and_to_q[i][j])

        # 2. Update AND factors f_{i,j}(p_i, q_j, z_{i,j})
        for i in range(k):
            for j in range(k):
                mp = p_to_and[i][j]
                mq = q_to_and[i][j]
                mz = m_col_to_z[i][j]
                if mode == "sum-product":
                    # z=0: (0,0),(0,1),(1,0); z=1: (1,1)
                    new_z = norm_sp(np.array([mp[0] * (mq[0] + mq[1]) + mp[1] * mq[0], mp[1] * mq[1]]))
                    new_p = norm_sp(np.array([mz[0] * (mq[0] + mq[1]), mz[0] * mq[0] + mz[1] * mq[1]]))
                    new_q = norm_sp(np.array([mz[0] * (mp[0] + mp[1]), mz[0] * mp[0] + mz[1] * mp[1]]))
                else:
                    new_z = norm_ms(np.array([
                        min(mp[0] + mq[0], mp[0] + mq[1], mp[1] + mq[0]),
                        mp[1] + mq[1],
                    ]))
                    new_p = norm_ms(np.array([
                        mz[0] + min(mq[0], mq[1]),
                        min(mz[0] + mq[0], mz[1] + mq[1]),
                    ]))
                    new_q = norm_ms(np.array([
                        mz[0] + min(mp[0], mp[1]),
                        min(mz[0] + mp[0], mz[1] + mp[1]),
                    ]))
                # Damp
                max_diff = max(max_diff, float(np.max(np.abs(new_z - m_and_to_z[i][j]))))
                max_diff = max(max_diff, float(np.max(np.abs(new_p - m_and_to_p[i][j]))))
                max_diff = max(max_diff, float(np.max(np.abs(new_q - m_and_to_q[i][j]))))
                m_and_to_z[i][j] = damping * m_and_to_z[i][j] + (1.0 - damping) * new_z
                m_and_to_p[i][j] = damping * m_and_to_p[i][j] + (1.0 - damping) * new_p
                m_and_to_q[i][j] = damping * m_and_to_q[i][j] + (1.0 - damping) * new_q

        # 3. Update Column-Sum Carry Factors g_j via exact prefix-suffix DP
        new_c_fwd = [m_c_fwd[j].copy() for j in range(n_cols + 1)]
        new_c_bwd = [m_c_bwd[j].copy() for j in range(n_cols + 1)]
        for col in range(n_cols):
            pairs = cols[col]
            m_len = len(pairs)
            c_in_max = c_max[col]
            c_out_max = c_max[col + 1]
            s_max = m_len + c_in_max
            nb = N_bits[col]

            # Build prefix DP over z_0..z_{m_len-1}
            if mode == "sum-product":
                pref = [None] * (m_len + 1)
                dp = np.zeros(m_len + 1)
                dp[0] = 1.0
                pref[0] = dp.copy()
                for t, (ii, jj) in enumerate(pairs):
                    mz = m_and_to_z[ii][jj]
                    nxt = np.zeros(m_len + 1)
                    nxt[:t + 1] += dp[:t + 1] * mz[0]
                    nxt[1:t + 2] += dp[:t + 1] * mz[1]
                    dp = nxt
                    pref[t + 1] = dp.copy()
                # Suffix DP
                suff = [None] * (m_len + 1)
                dp = np.zeros(m_len + 1)
                dp[0] = 1.0
                suff[m_len] = dp.copy()
                for t in range(m_len - 1, -1, -1):
                    ii, jj = pairs[t]
                    mz = m_and_to_z[ii][jj]
                    nxt = np.zeros(m_len + 1)
                    sz = m_len - t
                    nxt[:sz] += dp[:sz] * mz[0]
                    nxt[1:sz + 1] += dp[:sz] * mz[1]
                    dp = nxt
                    suff[t] = dp.copy()

                # Total z-sum distribution = pref[m_len] (length m_len+1)
                z_tot = pref[m_len]
                # Outgoing c_{col+1} forward message: sum_{z, c_in : z+c_in = nb + 2*c_out} z_tot[z]*m_c_fwd[col][c_in]
                out_fwd = np.zeros(c_out_max + 1)
                for co in range(c_out_max + 1):
                    target_s = nb + 2 * co
                    val = 0.0
                    for ci in range(max(0, target_s - m_len), min(c_in_max, target_s) + 1):
                        val += z_tot[target_s - ci] * m_c_fwd[col][ci]
                    out_fwd[co] = val
                new_c_fwd[col + 1] = norm_sp(out_fwd)

                # Outgoing c_col backward message
                out_bwd = np.zeros(c_in_max + 1)
                for ci in range(c_in_max + 1):
                    val = 0.0
                    for z_s in range(m_len + 1):
                        s = z_s + ci
                        if (s & 1) == nb and (s >> 1) <= c_out_max:
                            val += z_tot[z_s] * m_c_bwd[col + 1][s >> 1]
                    out_bwd[ci] = val
                new_c_bwd[col] = norm_sp(out_bwd)

                # Weight W(z_sum) = sum_{ci : (z_sum+ci)%2==nb} m_c_fwd[col][ci] * m_c_bwd[col+1][(z_sum+ci)//2]
                W_z = np.zeros(m_len + 1)
                for z_s in range(m_len + 1):
                    val = 0.0
                    for ci in range(c_in_max + 1):
                        s = z_s + ci
                        if (s & 1) == nb and (s >> 1) <= c_out_max:
                            val += m_c_fwd[col][ci] * m_c_bwd[col + 1][s >> 1]
                    W_z[z_s] = val

                # Outgoing message to each z_t
                for t, (ii, jj) in enumerate(pairs):
                    # Leave-one-out distribution of sum of other z's = convolve(pref[t][:t+1], suff[t+1][:m_len-t])
                    loo = np.convolve(pref[t][:t + 1], suff[t + 1][:m_len - t])
                    v0 = float(np.dot(loo, W_z[:m_len]))
                    v1 = float(np.dot(loo, W_z[1:m_len + 1]))
                    nz = norm_sp(np.array([v0, v1]))
                    max_diff = max(max_diff, float(np.max(np.abs(nz - m_col_to_z[ii][jj]))))
                    m_col_to_z[ii][jj] = damping * m_col_to_z[ii][jj] + (1.0 - damping) * nz
            else:
                INF = 1e6
                pref = [None] * (m_len + 1)
                dp = np.full(m_len + 1, INF)
                dp[0] = 0.0
                pref[0] = dp.copy()
                for t, (ii, jj) in enumerate(pairs):
                    mz = m_and_to_z[ii][jj]
                    nxt = np.full(m_len + 1, INF)
                    nxt[:t + 1] = np.minimum(nxt[:t + 1], dp[:t + 1] + mz[0])
                    nxt[1:t + 2] = np.minimum(nxt[1:t + 2], dp[:t + 1] + mz[1])
                    dp = nxt
                    pref[t + 1] = dp.copy()
                suff = [None] * (m_len + 1)
                dp = np.full(m_len + 1, INF)
                dp[0] = 0.0
                suff[m_len] = dp.copy()
                for t in range(m_len - 1, -1, -1):
                    ii, jj = pairs[t]
                    mz = m_and_to_z[ii][jj]
                    nxt = np.full(m_len + 1, INF)
                    sz = m_len - t
                    nxt[:sz] = np.minimum(nxt[:sz], dp[:sz] + mz[0])
                    nxt[1:sz + 1] = np.minimum(nxt[1:sz + 1], dp[:sz] + mz[1])
                    dp = nxt
                    suff[t] = dp.copy()

                z_tot = pref[m_len]
                out_fwd = np.full(c_out_max + 1, INF)
                for co in range(c_out_max + 1):
                    target_s = nb + 2 * co
                    best = INF
                    for ci in range(max(0, target_s - m_len), min(c_in_max, target_s) + 1):
                        v = z_tot[target_s - ci] + m_c_fwd[col][ci]
                        if v < best:
                            best = v
                    out_fwd[co] = best
                new_c_fwd[col + 1] = norm_ms(out_fwd)

                out_bwd = np.full(c_in_max + 1, INF)
                for ci in range(c_in_max + 1):
                    best = INF
                    for z_s in range(m_len + 1):
                        s = z_s + ci
                        if (s & 1) == nb and (s >> 1) <= c_out_max:
                            v = z_tot[z_s] + m_c_bwd[col + 1][s >> 1]
                            if v < best:
                                best = v
                    out_bwd[ci] = best
                new_c_bwd[col] = norm_ms(out_bwd)

                W_z = np.full(m_len + 1, INF)
                for z_s in range(m_len + 1):
                    best = INF
                    for ci in range(c_in_max + 1):
                        s = z_s + ci
                        if (s & 1) == nb and (s >> 1) <= c_out_max:
                            v = m_c_fwd[col][ci] + m_c_bwd[col + 1][s >> 1]
                            if v < best:
                                best = v
                    W_z[z_s] = best

                for t, (ii, jj) in enumerate(pairs):
                    # Tropical min-plus convolution of pref[t][:t+1] and suff[t+1][:m_len-t]
                    a_arr = pref[t][:t + 1]
                    b_arr = suff[t + 1][:m_len - t]
                    loo = np.full(m_len, INF)
                    for ia in range(len(a_arr)):
                        if a_arr[ia] < INF * 0.5:
                            loo[ia:ia + len(b_arr)] = np.minimum(loo[ia:ia + len(b_arr)], a_arr[ia] + b_arr)
                    v0 = float(np.min(loo + W_z[:m_len]))
                    v1 = float(np.min(loo + W_z[1:m_len + 1]))
                    nz = norm_ms(np.array([v0, v1]))
                    max_diff = max(max_diff, float(np.max(np.abs(nz - m_col_to_z[ii][jj]))))
                    m_col_to_z[ii][jj] = damping * m_col_to_z[ii][jj] + (1.0 - damping) * nz

        for j in range(1, n_cols):
            max_diff = max(max_diff, float(np.max(np.abs(new_c_fwd[j] - m_c_fwd[j]))))
            max_diff = max(max_diff, float(np.max(np.abs(new_c_bwd[j] - m_c_bwd[j]))))
            m_c_fwd[j] = damping * m_c_fwd[j] + (1.0 - damping) * new_c_fwd[j]
            m_c_bwd[j] = damping * m_c_bwd[j] + (1.0 - damping) * new_c_bwd[j]

        if max_diff < 1e-6:
            converged_iter = it + 1
            break

    # Decode final bit marginals for p and q
    p_hat = 0
    q_hat = 0
    bit_acc = 0
    free_bits = 0
    for i in range(k):
        if mode == "sum-product":
            b = prior_p[i].copy()
            for j in range(k):
                b *= m_and_to_p[i][j]
            b = norm_sp(b)
            bit = 1 if b[1] >= 0.5 else 0
        else:
            b = prior_p[i].copy()
            for j in range(k):
                b += m_and_to_p[i][j]
            bit = 1 if b[1] <= b[0] else 0
        p_hat |= (bit << i)
        if p_pin[i] is None:
            free_bits += 1
            if bit == ((p_true >> i) & 1):
                bit_acc += 1
    for j in range(k):
        if mode == "sum-product":
            b = prior_q[j].copy()
            for i in range(k):
                b *= m_and_to_q[i][j]
            b = norm_sp(b)
            bit = 1 if b[1] >= 0.5 else 0
        else:
            b = prior_q[j].copy()
            for i in range(k):
                b += m_and_to_q[i][j]
            bit = 1 if b[1] <= b[0] else 0
        q_hat |= (bit << j)
        if q_pin[j] is None:
            free_bits += 1
            if bit == ((q_true >> j) & 1):
                bit_acc += 1

    # Also check swapped (q_true, p_true) accuracy if symmetry unbroken
    if not break_sym:
        swap_acc = 0
        for i in range(k):
            if p_pin[i] is None and ((p_hat >> i) & 1) == ((q_true >> i) & 1):
                swap_acc += 1
        for j in range(k):
            if q_pin[j] is None and ((q_hat >> j) & 1) == ((p_true >> j) & 1):
                swap_acc += 1
        bit_acc = max(bit_acc, swap_acc)

    exact_ok = (p_hat * q_hat == N) and (1 < p_hat < N)
    return converged_iter < max_iters, converged_iter, bit_acc / max(1, free_bits), exact_ok


def run_bp_crt_kaa(N: int, k: int, A: int, d: int, alphas, moduli, mode: str = "sum-product",
                   damping: float = 0.6, max_iters: int = 120, break_sym: bool = False,
                   p_true: int = 0, q_true: int = 0, seed: int = 0):
    """
    Exact Sum-Product BP and Tropical Min-Sum on the Carry-Free Checkerboard K_{A,A} CRT Factor Graph!
    Nodes:
      - in_p[j1] (j1=0..A-1): holds digits {j1 + A*j2} of p (with p[0]=p[k-1]=1 pinned; optionally p[k-2] pinned)
      - in_q[j1] (j1=0..A-1): holds digits {j1 + A*j2} of q (with q[0]=q[k-1]=1 pinned; optionally q[k-2] pinned)
      - chk[m]   (m=0..A-1):  enforces P_m * Q_m === N (mod M_m) where
            P_m = sum_{j1} (u_{j1, m} * 2^(d*j1)) mod M_m, Q_m = sum_{j1} (v_{j1, m} * 2^(d*j1)) mod M_m!
    Edge messages between in_p[j1] and chk[m] live on residue r = (u_{j1, m} * 2^(d*j1)) mod M_m (length M_m).
    Inside chk[m], exact 1D circular convolution (sum-product or tropical min-plus) + bijection Q_m = N * P_m^-1 mod M_m!
    """
    rng = np.random.default_rng(seed)
    h = math.ceil(k / (A * d))
    dig_mask = (1 << d) - 1

    # Enumerate valid settings of each input node in_p[j1] and in_q[j1]
    def build_in_states(is_p: bool):
        states_per_node = []
        target_val = p_true if is_p else q_true
        for j1 in range(A):
            # Bit positions controlled by node j1: pos = (j1 + A*j2)*d + b for j2 in 0..h-1, b in 0..d-1, pos < k
            free_pos = []
            fixed_val = 0
            for j2 in range(h):
                for b in range(d):
                    pos = (j1 + A * j2) * d + b
                    if pos >= k:
                        continue
                    if pos == 0 or pos == k - 1:
                        fixed_val |= (1 << pos)
                    elif break_sym and k >= 4 and pos == k - 2:
                        if (target_val >> pos) & 1:
                            fixed_val |= (1 << pos)
                    else:
                        free_pos.append(pos)
            # Enumerate all 2^len(free_pos) local bit assignments
            n_st = 1 << len(free_pos)
            vals = np.full(n_st, fixed_val, dtype=np.int64)
            for idx_b, pos in enumerate(free_pos):
                bit_arr = ((np.arange(n_st, dtype=np.int64) >> idx_b) & 1) << pos
                vals |= bit_arr
            # Precompute residue contribution (u_{j1, m} * 2^(d*j1)) mod M_m for each m=0..A-1!
            # Notice: since M_m = 2^(A*d) - alpha_m, sum_{j2} dig_{j1+A*j2} * alpha_m^j2 * 2^(d*j1) === vals_j1 mod M_m!
            res_map = [vals % moduli[m] for m in range(A)]
            states_per_node.append((free_pos, vals, res_map))
        return states_per_node

    in_p = build_in_states(True)
    in_q = build_in_states(False)

    # Precompute modular inverse tables for each chk[m]: inv_N[m][P] = (N * P^-1) mod M_m (-1 if gcd(P, M_m) > 1)
    inv_N = []
    valid_P = []
    valid_Q = []
    for m in range(A):
        Mm = moduli[m]
        Nm = N % Mm
        vP, vQ = [], []
        for P in range(Mm):
            if math.gcd(P, Mm) == 1:
                Q = (Nm * pow(P, -1, Mm)) % Mm
                vP.append(P)
                vQ.append(Q)
        valid_P.append(np.array(vP, dtype=np.int64))
        valid_Q.append(np.array(vQ, dtype=np.int64))

    # Messages: chk_to_p[m][j1], p_to_chk[j1][m], chk_to_q[m][j1], q_to_chk[j1][m] (each array of len M_m)
    eps_noise = 0.05
    INF = 1e6

    def norm_sp(a):
        s = float(np.sum(a))
        return a / s if s > 1e-300 else np.ones_like(a) / len(a)

    def norm_ms(a):
        mn = float(np.min(a))
        return np.minimum(a - mn, INF)

    def init_msg(Mm):
        if mode == "sum-product":
            return norm_sp(1.0 + rng.uniform(-eps_noise, eps_noise, Mm))
        else:
            return norm_ms(rng.uniform(0.0, eps_noise, Mm))

    chk_to_p = [[init_msg(moduli[m]) for _ in range(A)] for m in range(A)]
    chk_to_q = [[init_msg(moduli[m]) for _ in range(A)] for m in range(A)]
    p_to_chk = [[init_msg(moduli[m]) for m in range(A)] for _ in range(A)]
    q_to_chk = [[init_msg(moduli[m]) for m in range(A)] for _ in range(A)]

    def circ_conv_sp(a, b):
        # Exact 1D circular convolution via FFT (fast and exact to 1e-15!)
        fa = np.fft.rfft(a)
        fb = np.fft.rfft(b)
        out = np.fft.irfft(fa * fb, n=len(a))
        return np.maximum(out, 0.0)

    def circ_conv_ms(a, b):
        # Exact 1D tropical min-plus circular convolution: out[(i+j)%M] = min_{i,j} (a[i] + b[j])
        M = len(a)
        idx = (np.arange(M)[:, None] - np.arange(M)[None, :]) % M
        # out[s] = min_i (a[i] + b[(s - i) % M])
        return np.min(a[None, :] + b[idx], axis=1)

    converged_iter = max_iters
    for it in range(max_iters):
        max_diff = 0.0

        # 1. Input nodes in_p[j1], in_q[j1] -> chk[m]
        for is_p, in_nodes, c2v, v2c in [
            (True, in_p, chk_to_p, p_to_chk),
            (False, in_q, chk_to_q, q_to_chk),
        ]:
            for j1 in range(A):
                free_pos, vals, res_map = in_nodes[j1]
                n_st = len(vals)
                if mode == "sum-product":
                    # Precompute per-state incoming weights from each m
                    inc = [c2v[m][j1][res_map[m]] for m in range(A)]
                    for m in range(A):
                        w = np.ones(n_st, dtype=np.float64)
                        for m2 in range(A):
                            if m2 != m:
                                w *= inc[m2]
                        out = np.bincount(res_map[m], weights=w, minlength=moduli[m]).astype(np.float64)
                        out = norm_sp(out)
                        max_diff = max(max_diff, float(np.max(np.abs(out - v2c[j1][m]))))
                        v2c[j1][m] = damping * v2c[j1][m] + (1.0 - damping) * out
                else:
                    inc = [c2v[m][j1][res_map[m]] for m in range(A)]
                    tot = np.zeros(n_st, dtype=np.float64)
                    for m in range(A):
                        tot += inc[m]
                    for m in range(A):
                        w = tot - inc[m]
                        out = np.full(moduli[m], INF, dtype=np.float64)
                        np.minimum.at(out, res_map[m], w)
                        out = norm_ms(out)
                        max_diff = max(max_diff, float(np.max(np.abs(out - v2c[j1][m]))))
                        v2c[j1][m] = damping * v2c[j1][m] + (1.0 - damping) * out

        # 2. Check nodes chk[m] -> in_p[j1], in_q[j1]
        for m in range(A):
            Mm = moduli[m]
            vP = valid_P[m]
            vQ = valid_Q[m]
            if mode == "sum-product":
                # Convolve all p_to_chk[*][m] -> dist_P (len Mm) and q_to_chk[*][m] -> dist_Q (len Mm)
                # Also build prefix/suffix for exact leave-one-out
                def build_loo_sp(msgs):
                    pref = [None] * (A + 1)
                    cur = np.zeros(Mm); cur[0] = 1.0
                    pref[0] = cur
                    for j in range(A):
                        cur = norm_sp(circ_conv_sp(cur, msgs[j]))
                        pref[j + 1] = cur
                    suff = [None] * (A + 1)
                    cur = np.zeros(Mm); cur[0] = 1.0
                    suff[A] = cur
                    for j in range(A - 1, -1, -1):
                        cur = norm_sp(circ_conv_sp(cur, msgs[j]))
                        suff[j] = cur
                    loos = [norm_sp(circ_conv_sp(pref[j], suff[j + 1])) for j in range(A)]
                    return pref[A], loos

                dist_P, loo_P = build_loo_sp([p_to_chk[j][m] for j in range(A)])
                dist_Q, loo_Q = build_loo_sp([q_to_chk[j][m] for j in range(A)])

                # Coupled target distributions on P and Q via Q = N * P^-1 mod Mm:
                # For outgoing to p[j1]: need sum_{P} [P = r + other_P] * dist_Q[N*P^-1]
                # = circular correlation of W_P[P] with loo_P[other_P]: out[r] = sum_o W_P[(r+o)%Mm] * loo_P[o]
                W_P = np.zeros(Mm)
                W_P[vP] = dist_Q[vQ]
                W_Q = np.zeros(Mm)
                W_Q[vQ] = dist_P[vP]

                for j1 in range(A):
                    # Reverse loo for correlation: out[r] = sum_o W[(r+o)%M] * loo[o] = sum_o W[(r-o)%M] * loo[(-o)%M]
                    rev_p = loo_P[j1][(-np.arange(Mm)) % Mm]
                    out_p = norm_sp(circ_conv_sp(W_P, rev_p))
                    rev_q = loo_Q[j1][(-np.arange(Mm)) % Mm]
                    out_q = norm_sp(circ_conv_sp(W_Q, rev_q))
                    max_diff = max(max_diff, float(np.max(np.abs(out_p - chk_to_p[m][j1]))))
                    max_diff = max(max_diff, float(np.max(np.abs(out_q - chk_to_q[m][j1]))))
                    chk_to_p[m][j1] = damping * chk_to_p[m][j1] + (1.0 - damping) * out_p
                    chk_to_q[m][j1] = damping * chk_to_q[m][j1] + (1.0 - damping) * out_q
            else:
                def build_loo_ms(msgs):
                    pref = [None] * (A + 1)
                    cur = np.full(Mm, INF); cur[0] = 0.0
                    pref[0] = cur
                    for j in range(A):
                        cur = norm_ms(circ_conv_ms(cur, msgs[j]))
                        pref[j + 1] = cur
                    suff = [None] * (A + 1)
                    cur = np.full(Mm, INF); cur[0] = 0.0
                    suff[A] = cur
                    for j in range(A - 1, -1, -1):
                        cur = norm_ms(circ_conv_ms(cur, msgs[j]))
                        suff[j] = cur
                    loos = [norm_ms(circ_conv_ms(pref[j], suff[j + 1])) for j in range(A)]
                    return pref[A], loos

                dist_P, loo_P = build_loo_ms([p_to_chk[j][m] for j in range(A)])
                dist_Q, loo_Q = build_loo_ms([q_to_chk[j][m] for j in range(A)])
                W_P = np.full(Mm, INF); W_P[vP] = dist_Q[vQ]
                W_Q = np.full(Mm, INF); W_Q[vQ] = dist_P[vP]
                for j1 in range(A):
                    rev_p = loo_P[j1][(-np.arange(Mm)) % Mm]
                    out_p = norm_ms(circ_conv_ms(W_P, rev_p))
                    rev_q = loo_Q[j1][(-np.arange(Mm)) % Mm]
                    out_q = norm_ms(circ_conv_ms(W_Q, rev_q))
                    max_diff = max(max_diff, float(np.max(np.abs(out_p - chk_to_p[m][j1]))))
                    max_diff = max(max_diff, float(np.max(np.abs(out_q - chk_to_q[m][j1]))))
                    chk_to_p[m][j1] = damping * chk_to_p[m][j1] + (1.0 - damping) * out_p
                    chk_to_q[m][j1] = damping * chk_to_q[m][j1] + (1.0 - damping) * out_q

        if max_diff < 1e-6:
            converged_iter = it + 1
            break

    # Decode bit marginals and check exact uniform-collapse entropy
    def decode_side(in_nodes, c2v):
        val_hat = 0
        ent_list = []
        free_list = []
        for j1 in range(A):
            free_pos, vals, res_map = in_nodes[j1]
            if mode == "sum-product":
                w = np.ones(len(vals), dtype=np.float64)
                for m in range(A):
                    w *= c2v[m][j1][res_map[m]]
                w = norm_sp(w)
                best_idx = int(np.argmax(w))
                # Bitwise marginals
                for pos in free_pos:
                    p1 = float(np.sum(w[((vals >> pos) & 1) == 1]))
                    p1_c = min(max(p1, 1e-12), 1.0 - 1e-12)
                    ent_list.append(-p1_c * math.log2(p1_c) - (1 - p1_c) * math.log2(1 - p1_c))
                    free_list.append((pos, 1 if p1 >= 0.5 else 0))
            else:
                w = np.zeros(len(vals), dtype=np.float64)
                for m in range(A):
                    w += c2v[m][j1][res_map[m]]
                best_idx = int(np.argmin(w))
                for pos in free_pos:
                    c1 = float(np.min(w[((vals >> pos) & 1) == 1]))
                    c0 = float(np.min(w[((vals >> pos) & 1) == 0]))
                    ent_list.append(0.0 if abs(c1 - c0) > 1e-3 else 1.0)
                    free_list.append((pos, 1 if c1 <= c0 else 0))
            val_hat |= int(vals[best_idx])
        return val_hat, free_list, float(np.mean(ent_list)) if ent_list else 0.0

    p_hat, p_free, p_ent = decode_side(in_p, chk_to_p)
    q_hat, q_free, q_ent = decode_side(in_q, chk_to_q)
    acc1 = sum(1 for pos, b in p_free if b == ((p_true >> pos) & 1)) + sum(1 for pos, b in q_free if b == ((q_true >> pos) & 1))
    if not break_sym:
        acc2 = sum(1 for pos, b in p_free if b == ((q_true >> pos) & 1)) + sum(1 for pos, b in q_free if b == ((p_true >> pos) & 1))
        acc1 = max(acc1, acc2)
    tot_free = max(1, len(p_free) + len(q_free))
    exact_ok = (p_hat * q_hat == N) and (1 < p_hat < N)
    return converged_iter < max_iters, converged_iter, acc1 / tot_free, exact_ok, 0.5 * (p_ent + q_ent)

print("  [2A] Tight Carry-Free Regime (log2(M) ~ 1.00*n, M_k << 2^(n/2)), 3 semiprimes x 3 restarts (1 sym-break bit, damp=0.6):")
print(f"  {'n':>3s} | {'A (log2M/n)':>11s} | {'Carry-SP (conv/acc/rec)':>24s} | {'Carry-MS (conv/acc/rec)':>24s} | {'CRT-SP (conv/acc/rec/H)':>26s} | {'CRT-MS (conv/acc/rec/H)':>26s}")
for n in [8, 10, 12, 14, 16, 18, 20, 22, 24]:
    k = n // 2
    semis = get_balanced_semiprimes(n, 3)
    res_csp, res_cms, res_ksp, res_kms = [], [], [], []
    mod_ratios = []
    A_used = 0
    for idx_s, (p_t, q_t, N) in enumerate(semis):
        A, d, alphas, moduli = pick_pseudo_mersenne_crt(n, N)
        A_used = A
        mod_ratios.append(math.log2(math.prod(moduli)) / n)
        for r in range(3):
            sd = 100 * n + 10 * idx_s + r
            res_csp.append(run_bp_carry_chain(N, k, "sum-product", 0.6, 100, True, p_t, q_t, sd))
            res_cms.append(run_bp_carry_chain(N, k, "min-sum", 0.6, 100, True, p_t, q_t, sd))
            res_ksp.append(run_bp_crt_kaa(N, k, A, d, alphas, moduli, "sum-product", 0.6, 100, True, p_t, q_t, sd))
            res_kms.append(run_bp_crt_kaa(N, k, A, d, alphas, moduli, "min-sum", 0.6, 80, True, p_t, q_t, sd))

    def fmt4(lst):
        c = 100.0 * sum(x[0] for x in lst) / len(lst)
        a = 100.0 * sum(x[2] for x in lst) / len(lst)
        r = 100.0 * sum(x[3] for x in lst) / len(lst)
        return f"{c:4.0f}% / {a:5.1f}% / {r:4.0f}%"

    def fmt5(lst):
        c = 100.0 * sum(x[0] for x in lst) / len(lst)
        a = 100.0 * sum(x[2] for x in lst) / len(lst)
        r = 100.0 * sum(x[3] for x in lst) / len(lst)
        h_ent = sum(x[4] for x in lst) / len(lst)
        return f"{c:3.0f}%/{a:4.1f}%/{r:3.0f}%/H={h_ent:.2f}"

    mr = sum(mod_ratios) / len(mod_ratios)
    print(f"  {n:3d} | A={A_used} ({mr:4.2f}n) | {fmt4(res_csp):>24s} | {fmt4(res_cms):>24s} | {fmt5(res_ksp):>26s} | {fmt5(res_kms):>26s}")

print("\n  [2B] Modulus-Slack Phase Transition at n=16 & n=18 (Tight M_k << 2^(n/2) vs Overconstrained M_k >= 2^(n/2-3)):")
for n_pt, A_pt, targets in [(16, 4, [16, 20, 24]), (18, 3, [18, 21, 24])]:
    k_pt = n_pt // 2
    semis = get_balanced_semiprimes(n_pt, 3)
    for tgt in targets:
        sp_r, ms_r = [], []
        m_max_list, mr_list = [], []
        for idx_s, (p_t, q_t, N) in enumerate(semis):
            A, d, alphas, moduli = pick_pseudo_mersenne_crt(n_pt, N, A=A_pt, min_log2_M=tgt)
            m_max_list.append(max(moduli))
            mr_list.append(math.log2(math.prod(moduli)) / n_pt)
            for r in range(2):
                sd = 700 * n_pt + 10 * idx_s + r
                sp_r.append(run_bp_crt_kaa(N, k_pt, A, d, alphas, moduli, "sum-product", 0.6, 80, True, p_t, q_t, sd))
                ms_r.append(run_bp_crt_kaa(N, k_pt, A, d, alphas, moduli, "min-sum", 0.6, 50, True, p_t, q_t, sd))
        sp_rec = 100.0 * sum(x[3] for x in sp_r) / len(sp_r)
        sp_h = sum(x[4] for x in sp_r) / len(sp_r)
        ms_rec = 100.0 * sum(x[3] for x in ms_r) / len(ms_r)
        print(
            f"    n={n_pt}, A={A_pt}, target log2M>={tgt:2d} (actual {np.mean(mr_list):.2f}n, max M_k={max(m_max_list):3d} vs 2^(k-3)={1<<(k_pt-3):3d}): "
            f"CRT-SP rec={sp_rec:5.1f}% (H={sp_h:.2f}) | CRT-MS rec={ms_rec:5.1f}%"
        )

# Verify exact paramagnetic fixed-point Jacobian contraction on H_CRT for A=3!
print("\n  [Exact Paramagnetic Fixed-Point Verification on H_CRT (A=3, N=1073=29*37)]:")
N_jac = 29 * 37
A_j, d_j, al_j, mod_j = pick_pseudo_mersenne_crt(12, N_jac, A=3)
# Perturb ONE incoming edge message at chk[0] by epsilon=1e-4 around uniform while keeping other A-1=2 edges uniform
M0 = mod_j[0]
rng_j = np.random.default_rng(7)
delta = rng_j.normal(0, 1.0, M0); delta -= np.mean(delta)
u_unif = np.ones(M0) / M0
m0 = u_unif + 1e-4 * delta
# Convolve m0 with u_unif (leaving 1 edge out of A=3 -> still 1 uniform edge!)
conv_out = np.fft.irfft(np.fft.rfft(m0) * np.fft.rfft(u_unif), n=M0)
print(
    f"    Modulus M0={M0} (A={A_j}): ||in_pert||_inf = {np.max(np.abs(m0 - u_unif)):.2e} -> "
    f"||out_pert after 1 chk||_inf = {np.max(np.abs(conv_out - u_unif)):.2e} (EXACT ZERO JACOBIAN!)"
)

# ============================================================================
# PART 3: EXHAUSTIVE ENERGY-LANDSCAPE & SPIN-GLASS DIAGNOSTICS (n = 8..18)
# ============================================================================
print("\n=== PART 3: EXHAUSTIVE ENERGY-LANDSCAPE & SPIN-GLASS DIAGNOSTICS (8-18 BITS) ===")

def analyze_landscape(E_vec: np.ndarray, m_bits: int, gs_indices: list, compute_barrier: bool = True):
    """Exact spin-glass diagnostics on hypercube {0,1}^m_bits."""
    N_states = 1 << m_bits
    # Distance to nearest true ground state
    idx_all = np.arange(N_states, dtype=np.int32)
    dist_gs = np.full(N_states, m_bits + 1, dtype=np.int32)
    for g in gs_indices:
        xor = idx_all ^ g
        # popcount via lookup
        d_g = np.zeros(N_states, dtype=np.int32)
        for b in range(m_bits):
            d_g += (xor >> b) & 1
        dist_gs = np.minimum(dist_gs, d_g)

    # Local minima check: E[x] <= E[x ^ (1<<b)] for all b in 0..m_bits-1, with E[x] > 1e-12
    is_loc_min = E_vec > 1e-12
    for b in range(m_bits):
        nbr = E_vec[idx_all ^ (1 << b)]
        is_loc_min &= (E_vec <= nbr + 1e-12)
    n_loc = int(np.sum(is_loc_min))
    loc_density = n_loc / N_states

    # Fitness-Distance Correlation (Pearson corr of dist_gs and E_vec)
    e_mean = float(np.mean(E_vec))
    e_std = float(np.std(E_vec))
    d_mean = float(np.mean(dist_gs))
    d_std = float(np.std(dist_gs))
    fdc = float(np.mean((dist_gs - d_mean) * (E_vec - e_mean)) / (d_std * e_std)) if e_std > 1e-15 else 0.0

    # 1-flip ground-state energy jump relative to random mean energy
    nbr1_energies = E_vec[dist_gs == 1]
    jump1_ratio = float(np.mean(nbr1_energies)) / e_mean if e_mean > 1e-15 else 0.0

    # Exact escape barrier from the lowest false local minimum to ground state (minimax Dijkstra!)
    barrier_ratio = float("nan")
    if compute_barrier and n_loc > 0 and N_states <= 4096:
        loc_indices = np.where(is_loc_min)[0]
        # Pick lowest-energy false local minimum
        best_trap = int(loc_indices[int(np.argmin(E_vec[loc_indices]))])
        E_trap = float(E_vec[best_trap])
        # Minimax Dijkstra from best_trap to any gs in gs_indices
        gs_set = set(gs_indices)
        peak = np.full(N_states, float("inf"))
        peak[best_trap] = E_trap
        pq = [(E_trap, best_trap)]
        saddle = float("inf")
        while pq:
            cur_p, u = heapq.heappop(pq)
            if cur_p > peak[u]:
                continue
            if u in gs_set:
                saddle = cur_p
                break
            for b in range(m_bits):
                v = u ^ (1 << b)
                npk = cur_p if cur_p > E_vec[v] else float(E_vec[v])
                if npk < peak[v]:
                    peak[v] = npk
                    heapq.heappush(pq, (npk, v))
        barrier_ratio = (saddle - E_trap) / e_mean if e_mean > 1e-15 else 0.0

    return n_loc, loc_density, fdc, jump1_ratio, barrier_ratio

def build_energies_grid(N: int, k: int, moduli):
    """Build exact 1D energy vectors over all 2^(2*(k-2)) free odd k-bit pairs (p, q)."""
    m_half = k - 2
    m_bits = 2 * m_half
    n_half = 1 << m_half
    # State index s = (xp << m_half) | xq
    s_all = np.arange(1 << m_bits, dtype=np.int64)
    xp = s_all >> m_half
    xq = s_all & (n_half - 1)
    p = (1 << (k - 1)) + 1 + 2 * xp
    q = (1 << (k - 1)) + 1 + 2 * xq
    prod = p * q

    gs_indices = np.where(prod == N)[0].tolist()
    # 1. H_quad = ((pq - N)/N)^2
    E_quad = ((prod - N).astype(np.float64) / float(N)) ** 2
    # 2. H_bit = popcount(pq ^ N)
    xor_val = prod ^ N
    E_bit = np.zeros(len(s_all), dtype=np.float64)
    for b in range(2 * k):
        E_bit += (xor_val >> b) & 1
    # 3. H_CRT_Ham = sum_m [pq != N mod M_m]
    E_crt_ham = np.zeros(len(s_all), dtype=np.float64)
    # 4. H_CRT_mod = sum_m min((pq-N)%M_m, (N-pq)%M_m) / M_m
    E_crt_mod = np.zeros(len(s_all), dtype=np.float64)
    # 5. H_CRT_cos = sum_m (1 - cos(2*pi*(pq-N)/M_m))
    E_crt_cos = np.zeros(len(s_all), dtype=np.float64)
    for Mm in moduli:
        diff = (prod - N) % Mm
        E_crt_ham += (diff != 0).astype(np.float64)
        d_mod = np.minimum(diff, Mm - diff).astype(np.float64) / float(Mm)
        E_crt_mod += d_mod
        E_crt_cos += 1.0 - np.cos((2.0 * math.pi / Mm) * diff)

    return m_bits, gs_indices, {
        "H_quad": E_quad,
        "H_bit": E_bit,
        "H_CRT_Ham": E_crt_ham,
        "H_CRT_mod": E_crt_mod,
        "H_CRT_cos": E_crt_cos,
    }

loc_scaling = {name: [] for name in ["H_quad", "H_bit", "H_CRT_Ham", "H_CRT_mod", "H_CRT_cos"]}
print(f"  {'n':>2s} | {'Hamiltonian':10s} | {'N_loc':>7s} | {'density':>8s} | {'FDC corr':>9s} | {'1-flip/<E>':>10s} | {'barrier/<E>':>11s}")
for n in [8, 10, 12, 14, 16, 18]:
    k = n // 2
    semis = get_balanced_semiprimes(n, 3 if n <= 16 else 2)
    agg = {name: [] for name in loc_scaling}
    for p_t, q_t, N in semis:
        A, d, alphas, moduli = pick_pseudo_mersenne_crt(n, N)
        m_bits, gs_idx, E_dict = build_energies_grid(N, k, moduli)
        for name, Ev in E_dict.items():
            agg[name].append(analyze_landscape(Ev, m_bits, gs_idx, compute_barrier=(n <= 16)))
    for name in ["H_quad", "H_bit", "H_CRT_Ham", "H_CRT_mod", "H_CRT_cos"]:
        rows = agg[name]
        mean_nloc = float(np.mean([r[0] for r in rows]))
        mean_dens = float(np.mean([r[1] for r in rows]))
        mean_fdc = float(np.mean([r[2] for r in rows]))
        mean_j1 = float(np.mean([r[3] for r in rows]))
        mean_bar = float(np.mean([r[4] for r in rows]))
        loc_scaling[name].append((n, mean_nloc))
        bar_str = f"{mean_bar:11.4f}" if not math.isnan(mean_bar) else f"{'---':>11s}"
        print(
            f"  {n:2d} | {name:10s} | {mean_nloc:7.1f} | {mean_dens:8.5f} | {mean_fdc:+9.4f} | {mean_j1:10.4f} | {bar_str}"
        )
    print("  " + "-" * 72)

print("  Local-minima growth slopes N_loc ~ 2^(alpha * n) (fitted on n=10..18):")
for name, pts in loc_scaling.items():
    xs = np.array([p[0] for p in pts if p[0] >= 10 and p[1] > 0], dtype=np.float64)
    ys = np.array([math.log2(p[1]) for p in pts if p[0] >= 10 and p[1] > 0], dtype=np.float64)
    if len(xs) >= 2:
        slope, intercept = np.polyfit(xs, ys, 1)
        print(f"    {name:10s}: alpha_loc = {slope:.4f} (vs max possible free-spin space 1.0000*n)")

# ============================================================================
# PART 4: SIMULATED ANNEALING (SA) & PARALLEL TEMPERING (PT) TTS_99 SCALING (8-22 BITS)
# ============================================================================
print("\n=== PART 4: SIMULATED ANNEALING & PARALLEL TEMPERING TTS_99 SCALING (8-22 BITS) ===")

def eval_energy_batch(xp, xq, k, N, moduli, kind):
    p = (1 << (k - 1)) + 1 + 2 * xp
    q = (1 << (k - 1)) + 1 + 2 * xq
    prod = p * q
    if kind == "H_quad":
        # Use log1p(|pq-N|) or scaled |pq-N|/sqrt(N) so temperature schedule is O(1) across ALL bit-lengths!
        # Wait: report BOTH standard QUBO (pq-N)^2 / N^2 AND log-energy? Keep pure Ising QUBO (pq-N)^2 / N^2
        # with adaptive scale = 1/N so ground-state barrier is O(1/N) -> actually scale by 1/sqrt(N) so delta_E ~ O(1)!
        # Better: pure |pq - N| / 2^(k) so typical single-bit flip is O(1) and min nonzero gap is 1/2^k!
        # Even more standard: pure quadratic QUBO scaled by (pq-N)^2 / (N * 2^0) vs normalized by median flip!
        return ((prod - N).astype(np.float64) / float(1 << k)) ** 2
    elif kind == "H_bit":
        xor_v = prod ^ N
        e = np.zeros_like(prod, dtype=np.float64)
        for b in range(2 * k):
            e += (xor_v >> b) & 1
        return e
    elif kind == "H_CRT_mod":
        e = np.zeros_like(prod, dtype=np.float64)
        for Mm in moduli:
            diff = (prod - N) % Mm
            e += np.minimum(diff, Mm - diff).astype(np.float64) / float(Mm)
        return e
    elif kind == "H_CRT_Ham":
        e = np.zeros_like(prod, dtype=np.float64)
        for Mm in moduli:
            e += ((prod - N) % Mm != 0).astype(np.float64)
        return e
    raise ValueError(kind)

def run_sa_batch(N: int, k: int, moduli, kind: str, n_runs: int, n_sweeps: int, seed: int = 0):
    """Vectorized Simulated Annealing across `n_runs` independent replicas simultaneously."""
    rng = np.random.default_rng(seed)
    m_half = k - 2
    m_bits = 2 * m_half
    mask_h = (1 << m_half) - 1
    xp = rng.integers(0, 1 << m_half, size=n_runs, dtype=np.int64)
    xq = rng.integers(0, 1 << m_half, size=n_runs, dtype=np.int64)
    E = eval_energy_batch(xp, xq, k, N, moduli, kind)

    # Calibrate initial & final temperatures automatically from empirical energy scale (fair across Hamiltonians!)
    e_std = max(1e-6, float(np.std(E)))
    if kind == "H_quad":
        T_hi = max(1.0, e_std * 0.5)
        T_lo = 1.0 / float(1 << (2 * k))  # resolve single-integer steps near pq = N!
        T_lo = max(T_lo, 1e-8)
    elif kind == "H_bit":
        T_hi = max(2.0, e_std * 1.5)
        T_lo = 0.15
    elif kind == "H_CRT_mod":
        T_hi = max(0.5, e_std * 2.0)
        T_lo = 0.005
    else:  # H_CRT_Ham
        T_hi = 1.5
        T_lo = 0.05

    solved = (E == 0.0)
    betas = np.geomspace(1.0 / T_hi, 1.0 / T_lo, n_sweeps)

    for sw in range(n_sweeps):
        beta = betas[sw]
        for step in range(m_bits):
            # Flip one random spin per replica
            bit = rng.integers(0, m_bits, size=n_runs)
            is_p = bit < m_half
            shift = np.where(is_p, bit, bit - m_half)
            toggle = np.int64(1) << shift
            nxp = np.where(is_p, xp ^ toggle, xp)
            nxq = np.where(is_p, xq, xq ^ toggle)
            nE = eval_energy_batch(nxp, nxq, k, N, moduli, kind)
            dE = nE - E
            accept = (dE <= 0.0) | (rng.random(n_runs) < np.exp(-np.clip(beta * dE, 0.0, 50.0)))
            # Keep already-solved replicas frozen at E=0
            accept &= (~solved)
            xp = np.where(accept, nxp, xp)
            xq = np.where(accept, nxq, xq)
            E = np.where(accept, nE, E)
            solved |= (E == 0.0)
        if np.all(solved):
            break

    p_succ = float(np.mean(solved))
    return p_succ

def run_pt_batch(N: int, k: int, moduli, kind: str, n_chains: int, n_reps: int, n_sweeps: int, seed: int = 0):
    """Vectorized Parallel Tempering (n_chains independent PT runs, each with n_reps temperature replicas)."""
    rng = np.random.default_rng(seed)
    m_half = k - 2
    m_bits = 2 * m_half
    xp = rng.integers(0, 1 << m_half, size=(n_chains, n_reps), dtype=np.int64)
    xq = rng.integers(0, 1 << m_half, size=(n_chains, n_reps), dtype=np.int64)
    E = eval_energy_batch(xp, xq, k, N, moduli, kind)
    e_std = max(1e-6, float(np.std(E)))
    if kind == "H_quad":
        T_hi, T_lo = max(1.0, e_std * 0.5), max(1e-8, 1.0 / float(1 << (2 * k)))
    elif kind == "H_bit":
        T_hi, T_lo = max(2.0, e_std * 1.5), 0.15
    elif kind == "H_CRT_mod":
        T_hi, T_lo = max(0.5, e_std * 2.0), 0.005
    else:
        T_hi, T_lo = 1.5, 0.05
    betas = np.geomspace(1.0 / T_hi, 1.0 / T_lo, n_reps)[None, :]  # (1, n_reps)

    solved_chain = np.any(E == 0.0, axis=1)
    for sw in range(n_sweeps):
        for _ in range(m_bits):
            bit = rng.integers(0, m_bits, size=(n_chains, n_reps))
            is_p = bit < m_half
            shift = np.where(is_p, bit, bit - m_half)
            toggle = np.int64(1) << shift
            nxp = np.where(is_p, xp ^ toggle, xp)
            nxq = np.where(is_p, xq, xq ^ toggle)
            nE = eval_energy_batch(nxp, nxq, k, N, moduli, kind)
            dE = nE - E
            accept = (dE <= 0.0) | (rng.random((n_chains, n_reps)) < np.exp(-np.clip(betas * dE, 0.0, 50.0)))
            accept &= (~solved_chain[:, None])
            xp = np.where(accept, nxp, xp)
            xq = np.where(accept, nxq, xq)
            E = np.where(accept, nE, E)
            solved_chain |= np.any(E == 0.0, axis=1)
        # Replica-exchange sweeps (even/odd pairs)
        for parity in (0, 1):
            for r in range(parity, n_reps - 1, 2):
                d_beta = betas[0, r + 1] - betas[0, r]
                dE_swap = E[:, r + 1] - E[:, r]
                # Accept prob = min(1, exp(d_beta * (E_{r+1} - E_r)))
                acc_sw = (d_beta * dE_swap >= 0.0) | (rng.random(n_chains) < np.exp(np.clip(d_beta * dE_swap, -50.0, 0.0)))
                acc_sw &= (~solved_chain)
                if np.any(acc_sw):
                    tmp_p = xp[acc_sw, r].copy(); xp[acc_sw, r] = xp[acc_sw, r + 1]; xp[acc_sw, r + 1] = tmp_p
                    tmp_q = xq[acc_sw, r].copy(); xq[acc_sw, r] = xq[acc_sw, r + 1]; xq[acc_sw, r + 1] = tmp_q
                    tmp_e = E[acc_sw, r].copy(); E[acc_sw, r] = E[acc_sw, r + 1]; E[acc_sw, r + 1] = tmp_e
        if np.all(solved_chain):
            break
    return float(np.mean(solved_chain))

def calc_tts99(total_work_per_run: float, p_succ: float) -> float:
    if p_succ <= 0.0:
        return float("inf")
    if p_succ >= 0.99:
        return total_work_per_run
    return total_work_per_run * math.log(0.01) / math.log(1.0 - p_succ)

sa_tts = {knd: [] for knd in ["H_quad", "H_bit", "H_CRT_mod", "H_CRT_Ham"]}
pt_tts = {knd: [] for knd in ["H_quad", "H_bit", "H_CRT_mod"]}

print("  [4A] Simulated Annealing TTS_99 (spin-flip evaluations to 99% factor recovery, 8-24 bits):")
print(f"  {'n':>2s} | {'sweeps':>6s} | {'runs':>5s} | {'H_quad (p / TTS99)':>20s} | {'H_bit (p / TTS99)':>20s} | {'H_CRT_mod (p / TTS99)':>22s} | {'H_CRT_Ham (p / TTS99)':>22s}")
for n in [8, 10, 12, 14, 16, 18, 20, 22, 24]:
    k = n // 2
    m_bits = 2 * (k - 2)
    semis = get_balanced_semiprimes(n, 2)
    n_sweeps = 20 if n <= 12 else (40 if n <= 16 else (70 if n <= 20 else 110))
    n_runs = 256 if n <= 16 else (512 if n <= 20 else 1024)
    work_per_run = n_sweeps * m_bits
    cols_out = {}
    for kind in ["H_quad", "H_bit", "H_CRT_mod", "H_CRT_Ham"]:
        ps = []
        for idx_s, (p_t, q_t, N) in enumerate(semis):
            _, _, _, moduli = pick_pseudo_mersenne_crt(n, N)
            ps.append(run_sa_batch(N, k, moduli, kind, n_runs, n_sweeps, seed=500 * n + idx_s))
        p_avg = float(np.mean(ps))
        tts = calc_tts99(work_per_run, p_avg)
        if not math.isinf(tts):
            sa_tts[kind].append((n, tts))
        tts_s = f"{tts:9.0f}" if not math.isinf(tts) else f"{'>' + str(int(work_per_run * n_runs * 2)):>9s}"
        cols_out[kind] = f"{p_avg:5.3f} / {tts_s}"
    print(
        f"  {n:2d} | {n_sweeps:6d} | {n_runs:5d} | {cols_out['H_quad']:>20s} | {cols_out['H_bit']:>20s} | "
        f"{cols_out['H_CRT_mod']:>22s} | {cols_out['H_CRT_Ham']:>22s}"
    )

print("\n  [4B] Parallel Tempering (R=6 replicas) TTS_99 (total spin-flip evaluations across replicas):")
print(f"  {'n':>2s} | {'H_quad PT (p / TTS99)':>22s} | {'H_bit PT (p / TTS99)':>22s} | {'H_CRT_mod PT (p / TTS99)':>24s}")
for n in [10, 12, 14, 16, 18, 20]:
    k = n // 2
    m_bits = 2 * (k - 2)
    semis = get_balanced_semiprimes(n, 2)
    n_reps = 6
    n_sweeps = 25 if n <= 14 else (50 if n <= 18 else 80)
    n_chains = 128 if n <= 16 else 256
    work_per_chain = n_sweeps * m_bits * n_reps
    cols_out = {}
    for kind in ["H_quad", "H_bit", "H_CRT_mod"]:
        ps = []
        for idx_s, (p_t, q_t, N) in enumerate(semis):
            _, _, _, moduli = pick_pseudo_mersenne_crt(n, N)
            ps.append(run_pt_batch(N, k, moduli, kind, n_chains, n_reps, n_sweeps, seed=900 * n + idx_s))
        p_avg = float(np.mean(ps))
        tts = calc_tts99(work_per_chain, p_avg)
        if not math.isinf(tts):
            pt_tts[kind].append((n, tts))
        tts_s = f"{tts:9.0f}" if not math.isinf(tts) else f"{'inf':>9s}"
        cols_out[kind] = f"{p_avg:5.3f} / {tts_s}"
    print(f"  {n:2d} | {cols_out['H_quad']:>22s} | {cols_out['H_bit']:>22s} | {cols_out['H_CRT_mod']:>24s}")

print("\n  Fitted exponential TTS_99 scaling slopes TTS_99(n) ~ 2^(gamma * n) (n >= 10):")
for tag, dct in [("SA", sa_tts), ("PT", pt_tts)]:
    for kind, pts in dct.items():
        pts_fit = [(nn, tt) for nn, tt in pts if nn >= 10]
        if len(pts_fit) >= 3:
            xs = np.array([p[0] for p in pts_fit], dtype=np.float64)
            ys = np.array([math.log2(p[1]) for p in pts_fit], dtype=np.float64)
            slope, _ = np.polyfit(xs, ys, 1)
            print(f"    {tag} {kind:10s}: gamma = {slope:.4f} (n={pts_fit[0][0]}..{pts_fit[-1][0]}; vs trial div 0.5000, brute force (p,q) 1.0000)")

# ============================================================================
# PART 5: EXACT TROPICAL (MIN-PLUS) BARVINOK RANK & FOOLING-SET VERIFICATION
# ============================================================================
print("\n=== PART 5: EXACT TROPICAL (MIN-PLUS) RANK, FOOLING SETS & NON-CANCELLATION AUDIT ===")
print("  [5A] Tier-1 Tropical Barvinok Rank Lower Bound via Exact Independent Fooling Sets (M = MA * MB):")
for k, MA, MB in [
    (4, 15, 17),       # n=8
    (5, 31, 33),       # n=10
    (6, 63, 65),       # n=12
    (7, 127, 129),     # n=14
    (8, 255, 257),     # n=16
]:
    n = 2 * k
    half = k // 2
    P_lo, P_hi = 1 << (k - 1), 1 << k
    mask_lo = (1 << half) - 1
    # Map each balanced pair (p, q) -> row r(p,q) = (pA, qA, pq % MA), col c(p,q) = (pB, qB, pq % MB)
    pairs = []
    cnt_A, cnt_B = {}, {}
    for p in range(P_lo, P_hi):
        pA, pB = p & mask_lo, p >> half
        for q in range(P_lo, P_hi):
            qA, qB = q & mask_lo, q >> half
            N = p * q
            kA = (pA, qA, N % MA)
            kB = (pB, qB, N % MB)
            pairs.append((pA, qA, pB, qB, N % MA, N % MB))
            cnt_A[kA] = cnt_A.get(kA, 0) + 1
            cnt_B[kB] = cnt_B.get(kB, 0) + 1
    N_diag = len(pairs)
    # Exact total ones in D[(p,q), (p',q')]
    ones_D = 0
    for p in range(P_lo, P_hi):
        pA, pB = p & mask_lo, p >> half
        for q in range(P_lo, P_hi):
            qA, qB = q & mask_lo, q >> half
            X = p * q
            ones_D += cnt_A[(pA, qA, X % MA)] * cnt_B[(pB, qB, X % MB)]
    turan_lb = (N_diag * N_diag) / (2 * ones_D - N_diag)

    # Also construct an EXPLICIT verified fooling set I (D[i,j] == 0 and D[j,i] == 0 for all i != j in I!) for n <= 12
    explicit_str = ""
    if n <= 12:
        # Build conflict buckets: pair i conflicts with pair j iff (pA_i+pB_j)(qA_i+qB_j) matches rA_i mod MA AND rB_j mod MB
        # Fast exact greedy independent set!
        by_A = {}
        by_B = {}
        for idx, (pA, qA, pB, qB, nA, nB) in enumerate(pairs):
            by_A.setdefault((pA, qA, nA), []).append(idx)
            by_B.setdefault((pB, qB, nB), []).append(idx)
        # Build adjacency list of conflict graph H
        adj = [set() for _ in range(N_diag)]
        for p in range(P_lo, P_hi):
            pA, pB = p & mask_lo, p >> half
            for q in range(P_lo, P_hi):
                qA, qB = q & mask_lo, q >> half
                X = p * q
                L_i = by_A[(pA, qA, X % MA)]
                L_j = by_B[(pB, qB, X % MB)]
                for ii in L_i:
                    for jj in L_j:
                        if ii != jj:
                            adj[ii].add(jj)
                            adj[jj].add(ii)
        # Greedy minimum-degree independent set
        order = sorted(range(N_diag), key=lambda u: len(adj[u]))
        blocked = [False] * N_diag
        indep = []
        for u in order:
            if not blocked[u]:
                indep.append(u)
                blocked[u] = True
                for v in adj[u]:
                    blocked[v] = True
        # Strictly verify 0 off-diagonal conflicts inside indep!
        for a in range(len(indep)):
            u = indep[a]
            for b in range(a + 1, len(indep)):
                assert indep[b] not in adj[u], "Fooling-set conflict!"
        explicit_str = f" | VERIFIED explicit fooling set |I|={len(indep):4d} ({math.log2(len(indep)):5.2f}b, /n={math.log2(len(indep))/n:.4f})"

    print(
        f"  n={n:2d} (MA={MA:3d}, MB={MB:3d}): N_diag=2^{n-2:<2d}, ||D||_1/N_diag={ones_D/N_diag:4.2f} | "
        f"Turan tropical rank LB={turan_lb:7.1f} ({math.log2(turan_lb):5.2f}b, /n={math.log2(turan_lb)/n:.4f}){explicit_str}"
    )

print("\n  [5B] Exact Tropical Non-Cancellation Obstruction for Crossing:")
print("    In (+, x): Octonion identity 2[x=v][y=u] = R + C relies on sigma(p,q)*sigma(p',q') + sigma(p,q')*sigma(p',q) = 0.")
print("    In (min, +): min(R_trop(x,y,u,v), C_trop(x,y,u,v)) <= R_trop(x,y,u,v) ALWAYS; no finite C_trop can lift")
print("    an unwanted finite entry R_trop(x,y,u,v) = 0 back to +inf! Hence any tropical crossing decomposition")
print("    [x=v][y=u]_trop = min_i A_i requires EVERY A_i >= [x=v][y=u]_trop pointwise => every A_i is zero ONLY")
print("    on {(x,y,u,v) : x=v, y=u}, so sum_i bc_row(A_i) >= 2^(2*lambda) (ZERO crossing compression: rho_trop = 1.0000!).")
