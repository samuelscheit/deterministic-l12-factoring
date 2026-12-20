# Exact matrix rank audit for:
# 1. Divisibility tensor D(p, N) = [p | N and N/p in range] (1.50n external bits: p and N, q summed out!)
# 2. Closed scalar partition function C(N) = #{p in range : p | N} (1.00n external bits: ONLY N!)
# 3. Prefix divisor count C_pref(N) = #{p in [L, R) : p | N} (1.00n external bits: ONLY N!)
# 4. Sum-of-divisors sigma(N) (which factors semiprimes via p + q = sigma(N) - N - 1)
# across binary splits (low/high, even/odd, random) and CRT modulus splits!

import math
import random
import numpy as np

MOD = 1_000_000_007

def exact_rank_dense_mod(mat):
    """Exact rank over F_MOD of dense integer matrix."""
    rows = [[v % MOD for v in r] for r in mat]
    nr = len(rows)
    nc = len(rows[0])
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

def exact_rank_sparse_01(edges):
    """Exact rank over F_MOD of sparse 0/1 matrix given by (r_key, c_key) pairs."""
    row_map = {}
    col_map = {}
    rows_dict = {}
    for r, c in edges:
        if r not in row_map:
            row_map[r] = len(row_map)
        if c not in col_map:
            col_map[c] = len(col_map)
        ri = row_map[r]
        ci = col_map[c]
        rows_dict.setdefault(ri, {})[ci] = 1
    pivots = {}
    rank = 0
    for ri in range(len(row_map)):
        row = rows_dict[ri]
        while row:
            c = min(row.keys())
            if c not in pivots:
                inv = pow(row[c], MOD - 2, MOD)
                if inv != 1:
                    row = {k: (v * inv) % MOD for k, v in row.items()}
                pivots[c] = row
                rank += 1
                break
            else:
                prow = pivots[c]
                f = row[c]
                for k, pv in prow.items():
                    nv = (row.get(k, 0) - f * pv) % MOD
                    if nv == 0:
                        row.pop(k, None)
                    else:
                        row[k] = nv
    return rank, len(row_map), len(col_map)

def extract_bits(val, positions):
    out = 0
    for idx, pos in enumerate(positions):
        if (val >> pos) & 1:
            out |= (1 << idx)
    return out

def audit_D_pN(k_bits: int):
    """D(p, N) = [p | N and q = N/p in [2^(k-1), 2^k)] for p in [2^(k-1), 2^k), n = 2k."""
    n = 2 * k_bits
    lo = 1 << (k_bits - 1)
    hi = 1 << k_bits
    # Pairs (p, N = p*q) with p, q in [lo, hi) (balanced k-bit factors!)
    pairs = [(p, p * q) for p in range(lo, hi) for q in range(lo, hi)]
    # Also test full range [1, 2^k)
    pairs_full = [(p, p * q) for p in range(1, hi) for q in range(1, hi)]
    print(f"\n=== 1. DIVISIBILITY TENSOR D(p, N) = [p | N, q < 2^k]: k={k_bits}, n={n}b (0.75n={0.75*n:.1f}b) ===")
    half_k = k_bits // 2
    rng = random.Random(77)

    for tag, plist in [("Balanced [2^(k-1),2^k)", pairs), ("Full [1,2^k)", pairs_full)]:
        print(f"  -- {tag} ({len(plist)} ones) --")
        def run_split(label, pA, NA):
            pB = [i for i in range(k_bits) if i not in pA]
            NB = [i for i in range(n) if i not in NA]
            edges = [((extract_bits(p, pA), extract_bits(N, NA)), (extract_bits(p, pB), extract_bits(N, NB))) for p, N in plist]
            rk, nr, nc = exact_rank_sparse_01(edges)
            print(f"    {label:28s} | rank={rk:5d} (log2={math.log2(rk):6.3f}b, /n={math.log2(rk)/n:.4f}) | rows={nr:5d}, cols={nc:5d}")
            return math.log2(rk) / n

        run_split("Low/High (p_lo,N_lo vs hi)", list(range(half_k)), list(range(k_bits)))
        run_split("Even/Odd bits", list(range(0, k_bits, 2)), list(range(0, n, 2)))
        run_split("A=p, B=N", list(range(k_bits)), [])
        ratios = []
        for t in range(6):
            pA = sorted(rng.sample(range(k_bits), half_k))
            NA = sorted(rng.sample(range(n), k_bits))
            ratios.append(run_split(f"Random balanced #{t+1}", pA, NA))
        avg = sum(ratios) / len(ratios)
        print(f"    --> Mean random balanced rank/n = {avg:.4f} => S/n >= {2*avg:.4f}")

def audit_C_N(n_bits: int):
    """Closed scalar partition function C(N) = #{p in range : p | N} (ONLY N as external bits!)."""
    half = n_bits // 2
    N_lim = 1 << n_bits
    P_lo = 1 << (half - 1)
    P_hi = 1 << half
    print(f"\n=== 2. CLOSED SCALAR PARTITION FUNCTION C(N) (ONLY N!): n={n_bits}b (0.50n={0.5*n_bits:.1f}b, matrix {1<<half}x{1<<half}) ===")

    # Precompute functions of N in [0, 2^n):
    # f1(N) = #{p in [2^(n/2-1), 2^(n/2)) : p | N and N/p in [2^(n/2-1), 2^(n/2))} (balanced factor count)
    # f2(N) = #{p in [2^(n/2-1), 3*2^(n/2-2)) : p | N and N/p < 2^(n/2)} (prefix-filtered factor count)
    # f3(N) = total divisor count d(N) (for N >= 1)
    # f4(N) = sum of divisors sigma(N) (for N >= 1)
    # f5(N) = [N has a balanced factor] (Boolean indicator of having a balanced factor!)
    f1 = [0] * N_lim
    f2 = [0] * N_lim
    mid = P_lo + (P_hi - P_lo) // 2
    for p in range(P_lo, P_hi):
        for q in range(P_lo, P_hi):
            N = p * q
            if N < N_lim:
                f1[N] += 1
                if p < mid:
                    f2[N] += 1
    f3 = [0] * N_lim
    f4 = [0] * N_lim
    for d in range(1, N_lim):
        for m in range(d, N_lim, d):
            f3[m] += 1
            f4[m] += d
    f5 = [1 if v > 0 else 0 for v in f1]

    rng = random.Random(99)
    splits = [
        ("Low/High N", list(range(half))),
        ("Even/Odd N", list(range(0, n_bits, 2))),
        ("Random split #1", sorted(rng.sample(range(n_bits), half))),
        ("Random split #2", sorted(rng.sample(range(n_bits), half))),
    ]

    for fname, arr in [
        ("C_bal(N) [balanced pairs]", f1),
        ("C_pref(N) [prefix-1bit]", f2),
        ("d(N) [all divisors]", f3),
        ("sigma(N) [sum divisors]", f4),
        ("I_bal(N) [Boolean >0]", f5),
    ]:
        print(f"  Function: {fname}")
        for slabel, NA in splits:
            NB = [i for i in range(n_bits) if i not in NA]
            dimA = 1 << len(NA)
            dimB = 1 << len(NB)
            mat = [[0] * dimB for _ in range(dimA)]
            for N in range(N_lim):
                a = extract_bits(N, NA)
                b = extract_bits(N, NB)
                mat[a][b] = arr[N]
            rk = exact_rank_dense_mod(mat)
            print(f"    {slabel:18s} | rank={rk:4d} / {dimA:4d} (log2={math.log2(rk):5.2f}b, /n={math.log2(rk)/n_bits:.4f})")

def audit_C_N_CRT(moduli):
    """Closed scalar C(N) in CRT basis: N mod M_A vs N mod M_B."""
    M = math.prod(moduli)
    n_eff = math.log2(M)
    half_lim = int(math.isqrt(M)) + 1
    lo = half_lim // 2
    print(f"\n=== 3. CLOSED SCALAR C(N) IN CRT BASIS: moduli={moduli}, M={M} ({n_eff:.2f}b) ===")
    f1 = [0] * M
    for p in range(lo, half_lim):
        for q in range(lo, half_lim):
            N = p * q
            if N < M:
                f1[N] += 1
    f3 = [0] * M
    for d in range(1, M):
        for m in range(d, M, d):
            f3[m] += 1
    A = len(moduli)
    # Test all balanced-ish cuts
    for mask in range(1, (1 << A) - 1):
        T = [i for i in range(A) if (mask >> i) & 1]
        if T[0] != 0 or len(T) != A // 2:
            continue
        Tb = [i for i in range(A) if i not in T]
        MT = math.prod(moduli[i] for i in T)
        MTb = M // MT
        for fname, arr in [("C_bal(N)", f1), ("d(N)", f3)]:
            mat = [[0] * MTb for _ in range(MT)]
            for N in range(M):
                mat[N % MT][N % MTb] = arr[N]
            rk = exact_rank_dense_mod(mat)
            mmin = min(MT, MTb)
            print(
                f"  {fname:9s} | T={[moduli[i] for i in T]} ({MT}) vs {[moduli[i] for i in Tb]} ({MTb}) | "
                f"rank={rk:3d} / {mmin:3d} ({rk/mmin:.4f}, log2/log2M={math.log2(rk)/n_eff:.4f})"
            )

audit_D_pN(4)  # n = 8
audit_D_pN(6)  # n = 12
audit_C_N(10)  # n = 10 (32x32 matrices)
audit_C_N(12)  # n = 12 (64x64 matrices)
audit_C_N(14)  # n = 14 (128x128 matrices - fast!)
audit_C_N_CRT([5, 7, 8, 9])  # M = 2520
