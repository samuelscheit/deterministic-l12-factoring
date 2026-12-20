# Unconditional Mod-2 Perfect-Square Rank Theorem Verification for Tier 3 (C_bal(N) and d(N))
# plus CRT-basis rank scaling for Tier 2 D(p, N).
#
# Key identity:
#   d(N) mod 2     == [N is a perfect square]
#   C_bal(N) mod 2 == [N = x^2 with x in [2^(n/2-1), 2^(n/2))]
# Since rank_C(M) >= rank_{F_2}(M mod 2) for any integer matrix M, proving
# rank_{F_2}([N = x^2]) = Omega(2^(n/2)) across balanced splits unconditionally proves
# S >= (1.00 - o(1)) * n for ANY single-read-N tensor network computing d(N) or C_bal(N)!

import math
import random

def rank_f2_bitsets(rows_int):
    """Exact Gaussian elimination over F_2 using Python arbitrary-precision int bitsets (blazing fast!)."""
    basis = {}
    for row in rows_int:
        while row:
            lsb = row & -row
            if lsb in basis:
                row ^= basis[lsb]
            else:
                basis[lsb] = row
                break
    return len(basis)

def extract_bits(val, positions):
    out = 0
    for idx, pos in enumerate(positions):
        if (val >> pos) & 1:
            out |= (1 << idx)
    return out

print("=== PART 1: UNCONDITIONAL MOD-2 PERFECT-SQUARE RANK FOR C_bal(N) AND d(N) (BINARY SPLITS) ===")
rng = random.Random(2026)
for n in [10, 12, 14, 16, 18, 20]:
    half = n // 2
    dim = 1 << half
    x_lo = 1 << (half - 1)
    x_hi = 1 << half
    # Perfect squares in [2^(n-2), 2^n): exactly 2^(n/2 - 1) squares (all have C_bal(x^2) odd!)
    squares_bal = [x * x for x in range(x_lo, x_hi)]
    squares_all = [x * x for x in range(1, x_hi)]

    splits = [
        ("Low/High", list(range(half))),
        ("Even/Odd", list(range(0, n, 2))),
        ("Random  ", sorted(rng.sample(range(n), half))),
    ]
    line_parts = []
    for slabel, NA in splits:
        NB = [i for i in range(n) if i not in NA]
        # Build F_2 rows for C_bal mod 2
        row_bits = [0] * dim
        for sq in squares_bal:
            r = extract_bits(sq, NA)
            c = extract_bits(sq, NB)
            row_bits[r] ^= (1 << c)
        rk_bal = rank_f2_bitsets(row_bits)
        # Build F_2 rows for d(N) mod 2
        row_bits_all = [0] * dim
        for sq in squares_all:
            r = extract_bits(sq, NA)
            c = extract_bits(sq, NB)
            row_bits_all[r] ^= (1 << c)
        rk_all = rank_f2_bitsets(row_bits_all)
        line_parts.append(f"{slabel}: C_bal={rk_bal:4d}/{dim:4d} ({math.log2(rk_bal)/n:.4f}), d={rk_all:4d}/{dim:4d} ({math.log2(rk_all)/n:.4f})")
    print(f"  n={n:2d} (0.5n={half:2d}b): " + " | ".join(line_parts))

print("\n=== PART 2: UNCONDITIONAL MOD-2 PERFECT-SQUARE RANK IN CRT BASIS (M = MA * MB) ===")
for moduli in [
    [5, 7, 8, 9],           # M = 2520
    [7, 8, 9, 11],          # M = 5544
    [7, 11, 13, 16],        # M = 16016
    [13, 15, 16, 17],       # M = 53040
    [17, 19, 23, 25],       # M = 185725
    [29, 31, 32, 37],       # M = 1064416 (~ 2^20!)
]:
    M = math.prod(moduli)
    n_eff = math.log2(M)
    half = len(moduli) // 2
    MA = math.prod(moduli[:half])
    MB = M // MA
    x_hi = math.isqrt(M - 1) + 1
    x_lo = x_hi // 2
    row_bits = [0] * MA
    for x in range(x_lo, x_hi):
        sq = x * x
        row_bits[sq % MA] ^= (1 << (sq % MB))
    rk = rank_f2_bitsets(row_bits)
    # Count exact distinct squares mod MA (upper bound on rank_F2)
    distinct_sq_MA = len({(x * x) % MA for x in range(x_lo, x_hi)})
    print(
        f"  moduli={str(moduli):18s} (M={M:7d}, {n_eff:5.2f}b, MA={MA:4d}, MB={MB:4d}): "
        f"rank_F2(C_bal mod 2) = {rk:4d} / {distinct_sq_MA:4d} distinct sq mod MA "
        f"(log2={math.log2(rk):5.2f}b, /log2M={math.log2(rk)/n_eff:.4f})"
    )

print("\n=== PART 3: TIER 2 D(p, N) EXACT RANK IN CRT BASIS (p split binary, N split CRT) ===")
MOD = 1_000_000_007

def exact_rank_sparse_01(edges):
    row_map, col_map, rows_dict = {}, {}, {}
    for r, c in edges:
        if r not in row_map:
            row_map[r] = len(row_map)
        if c not in col_map:
            col_map[c] = len(col_map)
        rows_dict.setdefault(row_map[r], {})[col_map[c]] = 1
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
            prow = pivots[c]
            f = row[c]
            for k, pv in prow.items():
                nv = (row.get(k, 0) - f * pv) % MOD
                if nv == 0:
                    row.pop(k, None)
                else:
                    row[k] = nv
    return rank

for k, MA, MB in [
    (4, 15, 17),     # n=8
    (5, 31, 33),     # n=10
    (6, 63, 65),     # n=12
]:
    n = 2 * k
    hi = 1 << k
    pairs = [(p, p * q) for p in range(1, hi) for q in range(1, hi)]
    # Even/Odd split of p, CRT split (MA, MB) of N
    pA = list(range(0, k, 2))
    pB = list(range(1, k, 2))
    edges = [((extract_bits(p, pA), N % MA), (extract_bits(p, pB), N % MB)) for p, N in pairs]
    rk = exact_rank_sparse_01(edges)
    max_possible = min((1 << len(pA)) * MA, (1 << len(pB)) * MB)
    print(
        f"  n={n:2d} (k={k}, MA={MA:2d}, MB={MB:2d}): rank(D_CRT) = {rk:4d} / {max_possible:4d} "
        f"(log2={math.log2(rk):6.3f}b, /n={math.log2(rk)/n:.4f} => S/n >= {2*math.log2(rk)/n:.4f})"
    )
