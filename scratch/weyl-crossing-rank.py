# Compute EXACT row-rank and column-rank of the finite-d Weyl Leibniz crossing pieces B_k
# Identity on V_h = degree-h monomials in d variables (dim V_h = C(h+d-1, d-1)):
#   mu! * [mu=nu][gamma=delta] = <t^delta, d^mu (t^nu t^gamma)> - sum_{k=0}^{h-1} B_k(mu, gamma, delta, nu)
# where B_k(mu, gamma, delta, nu) = sum_{|sigma|=k} C(mu,sigma)*C(nu,sigma)*sigma! * <t^delta, t^{nu-sigma} d^{mu-sigma} t^gamma>.
# Also check exact rank of L = <t^delta, d^mu (t^nu t^gamma)> and partial sums!

import math

MOD = 1_000_000_007

def exact_rank_mod(mat):
    """Exact rank over F_MOD using Gaussian elimination (zero floating-point error)."""
    rows = [r[:] for r in mat]
    n_rows = len(rows)
    n_cols = len(rows[0])
    rank = 0
    for col in range(n_cols):
        pivot = -1
        for r in range(rank, n_rows):
            if rows[r][col] != 0:
                pivot = r
                break
        if pivot == -1:
            continue
        rows[rank], rows[pivot] = rows[pivot], rows[rank]
        inv = pow(rows[rank][col], MOD - 2, MOD)
        prow = rows[rank]
        for c in range(col, n_cols):
            prow[c] = (prow[c] * inv) % MOD
        for r in range(rank + 1, n_rows):
            factor = rows[r][col]
            if factor != 0:
                rrow = rows[r]
                for c in range(col, n_cols):
                    rrow[c] = (rrow[c] - factor * prow[c]) % MOD
        rank += 1
        if rank == n_rows:
            break
    return rank

def multi_indices(d: int, deg: int):
    res = []
    def rec(rem_vars, rem_deg, cur):
        if rem_vars == 1:
            res.append(tuple(cur + [rem_deg]))
            return
        for v in range(rem_deg + 1):
            rec(rem_vars - 1, rem_deg - v, cur + [v])
    rec(d, deg, [])
    return res

def fact_prod(a):
    p = 1
    for x in a:
        p *= math.factorial(x)
    return p

def binom_prod(a, b):
    p = 1
    for x, y in zip(a, b):
        if y < 0 or y > x:
            return 0
        p *= math.comb(x, y)
    return p

def test_weyl_crossing(d: int, h: int):
    Vh = multi_indices(d, h)
    N = len(Vh)
    idx = {m: i for i, m in enumerate(Vh)}
    lam = math.log2(N)
    Vk = [multi_indices(d, k) for k in range(h + 1)]
    M = N * N

    L_row = [[0] * M for _ in range(M)]
    L_col = [[0] * M for _ in range(M)]

    for i_mu, mu in enumerate(Vh):
        for i_ga, ga in enumerate(Vh):
            for i_nu, nu in enumerate(Vh):
                de = tuple(nu[r] + ga[r] - mu[r] for r in range(d))
                if de in idx:
                    i_de = idx[de]
                    val = (fact_prod(tuple(nu[r] + ga[r] for r in range(d))) // fact_prod(de)) % MOD
                    L_row[i_mu * N + i_ga][i_de * N + i_nu] = val
                    L_col[i_mu * N + i_de][i_ga * N + i_nu] = val

    Bk_rows = []
    Bk_cols = []
    for k in range(h + 1):
        R = [[0] * M for _ in range(M)]
        C = [[0] * M for _ in range(M)]
        for i_mu, mu in enumerate(Vh):
            for i_ga, ga in enumerate(Vh):
                for sig in Vk[k]:
                    alpha = tuple(mu[r] - sig[r] for r in range(d))
                    if any(a < 0 for a in alpha):
                        continue
                    tau = tuple(ga[r] - alpha[r] for r in range(d))
                    if any(t < 0 for t in tau):
                        continue
                    c1 = binom_prod(mu, sig) * (fact_prod(ga) // fact_prod(tau)) * fact_prod(sig)
                    for i_nu, nu in enumerate(Vh):
                        beta = tuple(nu[r] - sig[r] for r in range(d))
                        if any(b < 0 for b in beta):
                            continue
                        de = tuple(tau[r] + beta[r] for r in range(d))
                        if de in idx:
                            i_de = idx[de]
                            val = c1 * binom_prod(nu, sig)
                            R[i_mu * N + i_ga][i_de * N + i_nu] = (R[i_mu * N + i_ga][i_de * N + i_nu] + val) % MOD
                            C[i_mu * N + i_de][i_ga * N + i_nu] = (C[i_mu * N + i_de][i_ga * N + i_nu] + val) % MOD
        Bk_rows.append(R)
        Bk_cols.append(C)

    # Verify exact Leibniz identity mod MOD
    for r in range(M):
        for c in range(M):
            s = sum(Bk_rows[k][r][c] for k in range(h + 1)) % MOD
            assert s == L_row[r][c], f"Leibniz mismatch at ({r},{c})"

    rL = exact_rank_mod(L_row)
    cL = exact_rank_mod(L_col)
    print(f"\n=== Finite-d Weyl Algebra: d={d}, h={h}, dim V_h = {N} (lambda = {lam:.3f}b, full rank = {M}) ===")
    print(f"  L = d^mu t^nu: row_rank = {rL:4d} ({math.log2(rL):.2f}b), col_rank = {cL:4d} ({math.log2(cL):.2f}b), rho = {(math.log2(rL)+math.log2(cL))/(4*lam):.4f}")
    max_rho = (math.log2(rL) + math.log2(cL)) / (4 * lam)
    for k in range(h):
        rk = exact_rank_mod(Bk_rows[k])
        ck = exact_rank_mod(Bk_cols[k])
        rho_k = (math.log2(rk) + math.log2(ck)) / (4 * lam)
        max_rho = max(max_rho, rho_k)
        print(f"  B_{k} (dim V_k={len(Vk[k]):2d}): row_rank = {rk:4d} ({math.log2(rk):.2f}b), col_rank = {ck:4d} ({math.log2(ck):.2f}b), rho = {rho_k:.4f}")
    print(f"  --> Worst-piece rho = {max_rho:.4f} (vs Heisenberg VOA 0.7071, Octonions 0.9167)")

test_weyl_crossing(2, 3) # dim V_3 = 4
test_weyl_crossing(2, 5) # dim V_5 = 6
test_weyl_crossing(3, 2) # dim V_2 = 6
test_weyl_crossing(3, 3) # dim V_3 = 10
test_weyl_crossing(4, 2) # dim V_2 = 10
