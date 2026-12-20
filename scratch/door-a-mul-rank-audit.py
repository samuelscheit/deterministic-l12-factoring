# Exact matrix rank audit across bipartitions for:
# 1. Multiplication tensor T(p, q, N) = [p * q = N] under low/high, interleaved, and random bit splits
# 2. Multiplication tensor in CRT basis under random modulus bipartitions
# 3. CRT range indicator F(Q_0..Q_{A-1}) = [CRT_M(Q) < L] across all cuts T vs T_bar
# 4. Expected random-cut rank lower bound -> exact lower bound on S / n

import math
import random
import numpy as np

MOD = 1_000_000_007

def exact_rank_sparse_01(edges, n_rows, n_cols):
    """Exact rank over F_MOD of a sparse 0/1 matrix given by list of (r, c) ones."""
    # Map non-empty rows and cols to compact indices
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

    # Gaussian elimination over F_MOD on sparse rows
    pivots = {}  # col -> sparse row dict {c: val}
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
                factor = row[c]
                for k, pv in prow.items():
                    nv = (row.get(k, 0) - factor * pv) % MOD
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

def audit_mul_bit_splits(k_bits: int):
    """p, q in [0, 2^k), N = p*q in [0, 2^(2k)), total n = 2k bits."""
    n = 2 * k_bits
    P = 1 << k_bits
    print(f"\n=== 1. MULTIPLICATION TENSOR T(p, q, N) = [p*q = N]: k={k_bits}, n={n} bits (2^n = {1<<n}) ===")

    # Precompute all 2^n triples (p, q, p*q)
    triples = [(p, q, p * q) for p in range(P) for q in range(P)]

    def eval_split(label, pA, qA, NA):
        pB = [i for i in range(k_bits) if i not in pA]
        qB = [i for i in range(k_bits) if i not in qA]
        NB = [i for i in range(n) if i not in NA]
        edges = []
        for p, q, N in triples:
            a_key = (extract_bits(p, pA), extract_bits(q, qA), extract_bits(N, NA))
            b_key = (extract_bits(p, pB), extract_bits(q, qB), extract_bits(N, NB))
            edges.append((a_key, b_key))
        rk, nr, nc = exact_rank_sparse_01(edges, 0, 0)
        print(
            f"  {label:32s} | |pA|={len(pA)},|qA|={len(qA)},|NA|={len(NA):2d} | "
            f"rank={rk:6d} (log2={math.log2(rk):6.3f}, ratio/n={math.log2(rk)/n:.4f}) | "
            f"nonempty rows={nr:5d}, cols={nc:5d}"
        )
        return math.log2(rk) / n

    half_k = k_bits // 2
    # (a) Low/High split
    eval_split("Low/High (A=low, B=high)", list(range(half_k)), list(range(half_k)), list(range(k_bits)))
    # (b) Even/Odd bit split
    eval_split("Even/Odd bits", list(range(0, k_bits, 2)), list(range(0, k_bits, 2)), list(range(0, n, 2)))
    # (c) Separate p,q from N (A=(p,q), B=N)
    eval_split("Inputs vs Output (A=(p,q), B=N)", list(range(k_bits)), list(range(k_bits)), [])
    # (d) Separate p from q (A=p, B=(q,N))
    eval_split("A=p, B=(q,N)", list(range(k_bits)), [], [])
    # (e) Separate (p, low N) vs (q, high N)
    eval_split("A=(p, low N), B=(q, high N)", list(range(k_bits)), [], list(range(k_bits)))
    # (f) Random balanced bit splits
    rng = random.Random(42)
    ratios = []
    for trial in range(10):
        pA = sorted(rng.sample(range(k_bits), half_k))
        qA = sorted(rng.sample(range(k_bits), half_k))
        NA = sorted(rng.sample(range(n), k_bits))
        ratios.append(eval_split(f"Random balanced #{trial+1}", pA, qA, NA))
    avg_r = sum(ratios) / len(ratios)
    print(f"  --> Mean random balanced cut rank / n = {avg_r:.4f} => S/n >= 2 * {avg_r:.4f} = {2*avg_r:.4f}")

    # (g) Grouped-vertex random split: vertex i holds (p_i, q_i, N_{2i}, N_{2i+1}) for i=0..k-1
    g_ratios = []
    for trial in range(10):
        vA = sorted(rng.sample(range(k_bits), half_k))
        NA = []
        for i in vA:
            NA.extend([2 * i, 2 * i + 1])
        g_ratios.append(eval_split(f"Grouped-vertex random #{trial+1}", vA, vA, NA))
    avg_g = sum(g_ratios) / len(g_ratios)
    print(f"  --> Mean grouped-vertex random cut rank / n = {avg_g:.4f} => S/n >= 2 * {avg_g:.4f} = {2*avg_g:.4f}")

def audit_crt_mul_splits(moduli, P_lim):
    """T(p, q, N) where p, q < P_lim, N = p*q, inputs given as (p_i, q_i) on left nodes and N mod M_k on right nodes."""
    M = 1
    for m in moduli:
        M *= m
    n = math.log2(P_lim * P_lim)
    print(f"\n=== 2. CRT-BASIS MULTIPLICATION TENSOR: moduli={moduli} (M={M}, P={P_lim}, n={n:.2f}b) ===")
    triples = [(p, q, p * q) for p in range(P_lim) for q in range(P_lim)]
    # Suppose p, q are in binary bits on left, N is in CRT residues on right (like Checkerboard K_{A,A}!)
    k_bits = int(round(math.log2(P_lim)))
    A_cnt = len(moduli)
    rng = random.Random(123)
    ratios = []
    for trial in range(8):
        # Independent prob 1/2 for each bit of p, each bit of q, and each modulus m_k
        pA = [i for i in range(k_bits) if rng.random() < 0.5]
        qA = [i for i in range(k_bits) if rng.random() < 0.5]
        mA = [k for k in range(A_cnt) if rng.random() < 0.5]
        pB = [i for i in range(k_bits) if i not in pA]
        qB = [i for i in range(k_bits) if i not in qA]
        mB = [k for k in range(A_cnt) if k not in mA]
        edges = []
        for p, q, N in triples:
            a_key = (extract_bits(p, pA), extract_bits(q, qA), tuple(N % moduli[k] for k in mA))
            b_key = (extract_bits(p, pB), extract_bits(q, qB), tuple(N % moduli[k] for k in mB))
            edges.append((a_key, b_key))
        rk, nr, nc = exact_rank_sparse_01(edges, 0, 0)
        ratio = math.log2(rk) / n
        ratios.append(ratio)
        print(
            f"  Random CRT cut #{trial+1}: |pA|={len(pA)},|qA|={len(qA)},mA={[moduli[k] for k in mA]} | "
            f"rank={rk:6d} (log2={math.log2(rk):6.3f}, /n={ratio:.4f})"
        )
    # Also test balanced exact-half cut
    half_k = k_bits // 2
    half_m = A_cnt // 2
    pA, qA, mA = list(range(half_k)), list(range(half_k)), list(range(half_m))
    pB, qB, mB = list(range(half_k, k_bits)), list(range(half_k, k_bits)), list(range(half_m, A_cnt))
    edges = []
    for p, q, N in triples:
        a_key = (extract_bits(p, pA), extract_bits(q, qA), tuple(N % moduli[k] for k in mA))
        b_key = (extract_bits(p, pB), extract_bits(q, qB), tuple(N % moduli[k] for k in mB))
        edges.append((a_key, b_key))
    rk, _, _ = exact_rank_sparse_01(edges, 0, 0)
    print(f"  Balanced half cut (p_lo, q_lo, m_first_half): rank={rk} (log2={math.log2(rk):.3f}, /n={math.log2(rk)/n:.4f})")

def audit_crt_range_check(moduli, L):
    """Exact rank of F(Q_0..Q_{A-1}) = [CRT_M(Q) < L] across ALL nontrivial subsets T of moduli."""
    M = 1
    for m in moduli:
        M *= m
    A = len(moduli)
    print(f"\n=== 3. CRT RANGE CHECK F(Q) = [CRT_M(Q) < {L}]: moduli={moduli}, M={M} ({math.log2(M):.2f}b), L={L} ({math.log2(L):.2f}b) ===")
    for mask in range(1, (1 << A) - 1):
        T = [i for i in range(A) if (mask >> i) & 1]
        Tb = [i for i in range(A) if not ((mask >> i) & 1)]
        if T[0] != 0:  # avoid duplicate symmetric cuts
            continue
        MT = math.prod(moduli[i] for i in T)
        MTb = M // MT
        # Only Q in [0, L) have entry 1!
        edges = [(Q % MT, Q % MTb) for Q in range(L)]
        rk, nr, nc = exact_rank_sparse_01(edges, MT, MTb)
        lb = min(MT, MTb, L)
        print(
            f"  Cut T={[moduli[i] for i in T]} (MT={MT:3d}) vs {[moduli[i] for i in Tb]} (MTb={MTb:3d}) | "
            f"exact rank = {rk:3d} (log2={math.log2(rk):5.2f}b) | min(MT,MTb,L) = {lb:3d} | EXACT MATCH: {rk == lb}"
        )

audit_mul_bit_splits(4)  # n = 8 bits
audit_mul_bit_splits(6)  # n = 12 bits (4096 triples - fast!)
audit_crt_mul_splits([5, 7, 9, 11], 64)  # M = 3465 < 4096; try [7, 8, 9, 11] = 5544 > 4096
audit_crt_mul_splits([7, 8, 9, 11], 64)  # n = 12 bits, M = 5544 > 4096!
audit_crt_range_check([5, 7, 8, 9], 50)  # M = 2520, L = 50 ~ sqrt(M)
