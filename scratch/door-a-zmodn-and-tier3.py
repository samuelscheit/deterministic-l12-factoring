# Target 2 Audit: Z/NZ Factor-Detecting Tensor Networks & Tier-3 Closed Scalars [1.00n, 1.414n)
# 1. Live exact verification of Euler Finite-Difference Factorial over Z/NZ:
#      L! === sum_{j=0}^L (-1)^(L-j) * C(L, j) * j^L (mod N)  =>  gcd(sum, N) = p!
# 2. Live test of Low-S Quadratic Exponential Sum Z = sum_{x=0}^{L-1} a^(x^2) mod N across real semiprimes
# 3. Exact Matrix Rank Audit of Factor-Detecting Scalars Z(N) across balanced binary splits (N_A, N_B):
#      - L! mod N  (for L = floor(2^(n/2) * 0.75))
#      - minFac(N)
#      - sum_{d=2}^L [d | N] * d  mod N
#      - [N has a balanced factor]
# 4. Exact small-n test of Minimum-Rank Integer Matrix Completion for factor-detecting Z(N)

import math
import random

MOD = 1_000_000_007

def exact_rank_dense_mod(mat):
    rows = [[v % MOD for v in r] for r in mat]
    nr, nc = len(rows), len(rows[0])
    rank = 0
    for c in range(nc):
        piv = -1
        for r in range(rank, nr):
            if rows[r][c] != 0:
                piv = r
                break
        if piv == -1:
            continue
        rows[rank], rows[piv] = rows[piv], rows[rank]
        inv = pow(rows[rank][c], MOD - 2, MOD)
        prow = rows[rank]
        if inv != 1:
            for j in range(c, nc):
                prow[j] = (prow[j] * inv) % MOD
        for r in range(rank + 1, nr):
            f = rows[r][c]
            if f != 0:
                rrow = rows[r]
                for j in range(c, nc):
                    rrow[j] = (rrow[j] - f * prow[j]) % MOD
        rank += 1
        if rank == nr:
            break
    return rank

def extract_bits(val, positions):
    out = 0
    for idx, pos in enumerate(positions):
        if (val >> pos) & 1:
            out |= (1 << idx)
    return out

print("=== PART 1: EULER FINITE-DIFFERENCE FACTORIAL SUM OVER Z/NZ ===")
# L! === sum_{j=0}^L (-1)^(L-j) * C(L, j) * j^L (mod N)
for p, q in [(11, 13), (13, 17), (17, 19), (29, 37), (47, 59), (131, 197)]:
    N = p * q
    L = math.isqrt(N)  # p <= L < q for all non-square semiprimes!
    total = 0
    # Compute C(L, j) iteratively mod N? Wait: division by j fails mod N when j = p!
    # So compute exact C(L, j) in Z (proving why C(L, j) mod N is NOT locally poly-time computable!)
    binom = 1
    for j in range(L + 1):
        term = (binom * pow(j, L, N)) % N
        if (L - j) % 2 == 1:
            total = (total - term) % N
        else:
            total = (total + term) % N
        binom = binom * (L - j) // (j + 1)
    # Verify exact match with L! mod N
    fac_mod = 1
    for k in range(1, L + 1):
        fac_mod = (fac_mod * k) % N
    assert total == fac_mod, f"Mismatch for N={N}: {total} != {fac_mod}"
    g = math.gcd(total, N)
    print(f"  N={N:5d} ({p:3d}*{q:3d}), L={L:3d}: Euler sum = {total:5d} == L! mod N | gcd(Z, N) = {g:3d} (exact factor!)")

print("\n=== PART 2: LOW-S QUADRATIC EXPONENTIAL SUM Z = sum_{x=0}^{L-1} a^(x^2) mod N ===")
# Has S = ((A-1)/4)*n on K_A (e.g., S = 0.75n at A=4, S = 1.25n at A=6), but does it factor N?
semiprimes = [
    (101, 103), (131, 197), (257, 389), (521, 787), (1031, 1601),
    (2053, 3079), (4099, 6151), (8209, 12289), (16411, 24593), (32771, 49157),
]
hits = 0
trials = 0
for p, q in semiprimes:
    N = p * q
    L = math.isqrt(N)
    for a in [2, 3, 5]:
        trials += 1
        # Evaluate sum_{x=0}^{L-1} a^(x^2) mod N
        s = 0
        for x in range(L):
            s = (s + pow(a, x * x, N)) % N
        g = math.gcd(s, N)
        if 1 < g < N:
            hits += 1
print(f"  Tested {trials} (N, a) pairs with L=floor(sqrt(N)): nontrivial gcd hits = {hits}/{trials} (expected ~ O(1/p) ~ 0)")

print("\n=== PART 3: EXACT MATRIX RANK OF FACTOR-DETECTING SCALARS Z(N) ACROSS BALANCED CUTS ===")
def min_fac(x):
    if x < 2:
        return x
    if x % 2 == 0:
        return 2
    d = 3
    while d * d <= x:
        if x % d == 0:
            return d
        d += 2
    return x

for n in [8, 10, 12, 14]:
    half = n // 2
    dim = 1 << half
    N_lim = 1 << n
    # Choose L = 3 * 2^(half - 2) (midpoint of balanced range [2^(half-1), 2^half)!)
    L = (3 * dim) // 4
    L_fac = math.factorial(L)

    z_fac = [0 if N < 2 else (L_fac % N) for N in range(N_lim)]
    z_min = [min_fac(N) for N in range(N_lim)]
    z_divsum = [0] * N_lim
    for d in range(2, L + 1):
        for m in range(d, N_lim, d):
            z_divsum[m] = (z_divsum[m] + d) % m if m > 0 else 0
    # Also test semiprime-only indicator: Z_semi(N) = p if N = p*q balanced semiprime (p<q), else 0
    is_prime = [True] * dim
    is_prime[0] = is_prime[1] = False
    for i in range(2, int(math.isqrt(dim)) + 1):
        if is_prime[i]:
            for j in range(i * i, dim, i):
                is_prime[j] = False
    bal_primes = [p for p in range(dim // 2, dim) if is_prime[p]]
    z_semi = [0] * N_lim
    for idx_i, p in enumerate(bal_primes):
        for q in bal_primes[idx_i + 1:]:
            z_semi[p * q] = p

    print(f"\n  n={n:2d} (matrix {dim}x{dim}, L={L}, #bal_primes={len(bal_primes)}):")
    NA_lh = list(range(half))
    NB_lh = list(range(half, n))
    NA_eo = list(range(0, n, 2))
    NB_eo = list(range(1, n, 2))
    for fname, arr in [
        ("L! mod N", z_fac),
        ("minFac(N)", z_min),
        ("sum_{d<=L}[d|N]d mod N", z_divsum),
        ("semi_p(N) [p if pq]", z_semi),
    ]:
        for slabel, NA, NB in [("Low/High", NA_lh, NB_lh), ("Even/Odd", NA_eo, NB_eo)]:
            mat = [[0] * dim for _ in range(dim)]
            for N in range(N_lim):
                mat[extract_bits(N, NA)][extract_bits(N, NB)] = arr[N]
            rk = exact_rank_dense_mod(mat)
            print(f"    {fname:24s} ({slabel}): rank = {rk:3d}/{dim:3d} (log2={math.log2(max(1,rk)):5.2f}b, /n={math.log2(max(1,rk))/n:.4f})")
