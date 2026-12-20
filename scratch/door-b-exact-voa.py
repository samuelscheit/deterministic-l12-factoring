"""
Exact F_p row/col rank computation of the Heisenberg VOA crossing pieces A_s
(Appendix B of eth-paper.pdf) for h = 2, 3, 4, 5, plus Tensor-Power Generating
Function rho_tensor evaluation.
"""

import math
from functools import lru_cache

MOD = 1_000_000_007


def partitions(n: int, max_part: int = None):
    """Return partitions of n as nonincreasing tuples, in lexicographic order."""
    if max_part is None:
        max_part = n
    if n == 0:
        return [()]
    res = []
    for first in range(min(n, max_part), 0, -1):
        for rest in partitions(n - first, first):
            res.append((first,) + rest)
    return res


def z_mu(mu):
    counts = {}
    for p in mu:
        counts[p] = counts.get(p, 0) + 1
    z = 1
    for k, m in counts.items():
        z *= (k ** m) * math.factorial(m)
    return z


def exact_rank_mod(mat):
    """Exact matrix rank over F_MOD."""
    if not mat or not mat[0]:
        return 0
    rows = [[v % MOD for v in r] for r in mat]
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


def comb_signed(k: int, j: int) -> int:
    """Generalized binomial coefficient C(k, j) for integer k, j >= 0."""
    if j < 0:
        return 0
    num = 1
    den = 1
    for i in range(j):
        num *= (k - i)
        den *= (i + 1)
    return num // den


def build_voa_tables(max_w: int):
    """
    Build all partitions up to max_w and compute a[r] acting on t^sigma
    using recursion (O2) of Appendix B, modulo MOD.
    """
    part_by_w = [partitions(w) for w in range(max_w + 1)]
    all_parts = []
    part_idx = {}
    for w in range(max_w + 1):
        for p in part_by_w[w]:
            part_idx[p] = len(all_parts)
            all_parts.append(p)

    # Precompute nabla_{-l} t^sigma = t^{sigma U {l}} and nabla_k t^sigma = k * mult_k(sigma) * t^{sigma \ {k}}
    def add_part(sig, l):
        return tuple(sorted(sig + (l,), reverse=True))

    def rem_part(sig, k):
        lst = list(sig)
        cnt = lst.count(k)
        if cnt == 0:
            return None, 0
        lst.remove(k)
        return tuple(lst), k * cnt

    # Table for a monomial a = t^mu: dict mapping (sigma_in, sigma_out) -> val mod MOD
    # where r = |sigma_out| - |sigma_in|.
    # Only compute for monomials of weight <= max_a_w.
    @lru_cache(maxsize=None)
    def op_table(mu):
        """Return dict: sig_in -> {sig_out: coeff mod MOD} for |sig_in|, |sig_out| <= max_w."""
        if len(mu) == 0:
            return {p: {p: 1} for p in all_parts}
        n = mu[0]
        rest = mu[1:]
        sub = op_table(rest)
        out = {}
        # (O2): a[r] = sum_{l>=n} C(l-1, n-1) nabla_{-l} a'[r-l]
        #            + sum_{k>=1} C(-k-1, n-1) a'[r+k] nabla_k
        for sig_in in all_parts:
            w_in = sum(sig_in)
            acc = {}
            # First sum: apply a' to sig_in -> tau, then multiply by t_l
            for tau, coeff in sub[sig_in].items():
                w_tau = sum(tau)
                for l in range(n, max_w - w_tau + 1):
                    c = (coeff * comb_signed(l - 1, n - 1)) % MOD
                    if c:
                        sig_out = add_part(tau, l)
                        acc[sig_out] = (acc.get(sig_out, 0) + c) % MOD
            # Second sum: apply nabla_k to sig_in -> tau, then a' to tau
            seen_k = set(sig_in)
            for k in seen_k:
                tau, mult_k = rem_part(sig_in, k)
                ck = (comb_signed(-k - 1, n - 1) * mult_k) % MOD
                if ck == 0:
                    continue
                for sig_out, coeff in sub[tau].items():
                    c = (ck * coeff) % MOD
                    if c:
                        acc[sig_out] = (acc.get(sig_out, 0) + c) % MOD
            out[sig_in] = {k: v for k, v in acc.items() if v != 0}
        return out

    return part_by_w, op_table


def expand_a_mu(mu):
    """
    Lemma 10: y_n = sum_{j=1}^n C(n, j) t_j,
    a^mu = prod_i (-1)^(mu_i - 1) y_{mu_i}.
    Returns dict: monomial_partition -> integer coeff.
    """
    poly = {(): 1}
    for n in mu:
        sign = -1 if (n - 1) % 2 else 1
        new_poly = {}
        for m, c in poly.items():
            for j in range(1, n + 1):
                cj = sign * math.comb(n, j)
                nm = tuple(sorted(m + (j,), reverse=True))
                new_poly[nm] = new_poly.get(nm, 0) + c * cj
        poly = new_poly
    return poly


def tensor_power_rho(r_list, c_list, N):
    """
    Compute exact asymptotic rho_tensor from our Tensor-Power Generating Function Theorem:
      rho_tensor = max_{alpha in [0, m]} (inf_x log2(x^-alpha sum r_s x^s) + inf_y log2(y^-alpha sum c_s y^s)) / (4 log2 N).
    """
    import numpy as np
    m = len(r_list) - 1
    r_arr = np.array(r_list, dtype=np.float64)
    c_arr = np.array(c_list, dtype=np.float64)
    idx = np.arange(m + 1, dtype=np.float64)

    def rate_fn(arr, alpha):
        # inf_{u in R} (log2 sum arr_s * exp(u*(s - alpha)))
        # convex in u; find via grid + golden section
        # Handle boundary alphas
        nz = np.where(arr > 0)[0]
        if alpha < nz[0] - 1e-12 or alpha > nz[-1] + 1e-12:
            return -1e9
        if abs(alpha - nz[0]) < 1e-12:
            return math.log2(arr[nz[0]])
        if abs(alpha - nz[-1]) < 1e-12:
            return math.log2(arr[nz[-1]])

        def f(u):
            vals = u * (idx[nz] - alpha) + np.log(arr[nz])
            mx = np.max(vals)
            return (mx + np.log(np.sum(np.exp(vals - mx)))) / math.log(2.0)

        lo, hi = -40.0, 40.0
        gr = (math.sqrt(5) - 1) / 2
        for _ in range(80):
            m1 = hi - gr * (hi - lo)
            m2 = lo + gr * (hi - lo)
            if f(m1) < f(m2):
                hi = m2
            else:
                lo = m1
        return f(0.5 * (lo + hi))

    best = -1e9
    best_alpha = 0.0
    for alpha in np.linspace(0.0, float(m), 401):
        val = (rate_fn(r_arr, alpha) + rate_fn(c_arr, alpha)) / (4.0 * math.log2(N))
        if val > best:
            best = val
            best_alpha = alpha
    return best, best_alpha


def analyze_voa(h: int):
    max_w = 3 * h  #Wait: s in [-2h, 2h], intermediate weight up to 2h + s <= 4h?
    # Actually max intermediate weight in Q_s(a, b) t^y on V_h:
    # b[h-s-i] t^y has weight 2h - s - i; a[s-h+i] t^y has weight s + i.
    # For s = 2h, i = 2h => weight 4h! Wait: if a[s-h+i] has weight <= h, can s=2h occur?
    # Let's use 4*h to be exact!
    max_w = 4 * h
    part_by_w, op_table = build_voa_tables(max_w)
    Vh = part_by_w[h]
    N = len(Vh)
    M = N * N
    lam = math.log2(N)
    h_fact = math.factorial(h) % MOD

    # Precompute a^mu polynomials and b^nu scaling
    a_polys = [expand_a_mu(mu) for mu in Vh]
    b_scales = [(math.factorial(h) // z_mu(nu)) % MOD for nu in Vh]

    # Precompute action of a^{<i>}[r] on V_h and on arbitrary sigma
    # Actually directly build A_s(x, y, u, v) for s in [-2h, 2h]
    # A_s(x, y, u, v) = [t^u] sum_{i=0}^{2h} (-1)^i a^{<i>}[s-h+i] b[h-s-i] t^y
    # For each (y, v, k_mid): compute vec_b[v, y, w_mid] = b^v[w_mid - h] t^y
    # For each (x, u, i, w_mid): compute coeff of t^u in a^{x, <i>}[h - w_mid] t^sigma
    b_ops = [op_table(nu) for nu in Vh]
    # Collect needed monomial tables for a_polys
    needed_monos = set()
    for poly in a_polys:
        needed_monos.update(poly.keys())
    a_mono_tables = {m: op_table(m) for m in needed_monos}

    # Build A_s matrices for s in [-2h, 2h]
    total_row = [[0] * M for _ in range(M)]
    r_exact = []
    c_exact = []
    r_bound = []
    c_bound = []

    print(f"\n=== EXACT HEISENBERG VOA AT h={h}, N=p({h})={N} (lam={lam:.3f}b, full rank={M}) ===")
    for s in range(-2 * h, 2 * h + 1):
        R_mat = [[0] * M for _ in range(M)]
        C_mat = [[0] * M for _ in range(M)]
        # Upper bounds from Appendix B
        rb = sum(len(part_by_w[s + i]) if 0 <= s + i <= max_w else 0 for i in range(2 * h + 1))
        cb = sum(len(part_by_w[2 * h - s - i]) if 0 <= 2 * h - s - i <= max_w else 0 for i in range(2 * h + 1))

        # Compute exact entries via (55):
        # A_s(x,y,u,v) = sum_{i=0}^{2h} (-1)^i sum_{|sig|=2h-s-i} [t^u] a^{<i>}[s-h+i] t^sig * [t^sig] b[h-s-i] t^y
        for i in range(2 * h + 1):
            w_sig = 2 * h - s - i
            if w_sig < 0 or w_sig > max_w:
                continue
            sign = MOD - 1 if (i % 2) else 1
            sigs = part_by_w[w_sig]
            if not sigs:
                continue
            # Precompute right factor B_fac[v][y][sig_idx] = [t^sig] b^v[h-s-i] t^y
            # and left factor A_fac[x][u][sig_idx] = [t^u] a^{x, <i>}[s-h+i] t^sig
            n_sig = len(sigs)
            sig_to_k = {sig: k for k, sig in enumerate(sigs)}

            B_fac = [[[0] * n_sig for _ in range(N)] for _ in range(N)]
            for iv in range(N):
                bop = b_ops[iv]
                bsc = b_scales[iv]
                for iy, ty in enumerate(Vh):
                    row = bop[ty]
                    for sig, val in row.items():
                        k = sig_to_k.get(sig)
                        if k is not None:
                            B_fac[iv][iy][k] = (val * bsc) % MOD

            A_fac = [[[0] * n_sig for _ in range(N)] for _ in range(N)]
            u_to_i = {tu: iu for iu, tu in enumerate(Vh)}
            for ix, poly in enumerate(a_polys):
                for m, mc in poly.items():
                    hp = sum(m)
                    binom = math.comb(hp + h, i)
                    if binom == 0:
                        continue
                    coef = (mc * binom * sign) % MOD
                    if coef == 0:
                        continue
                    mop = a_mono_tables[m]
                    for k, sig in enumerate(sigs):
                        for tu, val in mop[sig].items():
                            iu = u_to_i.get(tu)
                            if iu is not None:
                                A_fac[ix][iu][k] = (A_fac[ix][iu][k] + coef * val) % MOD

            for ix in range(N):
                for iy in range(N):
                    for iu in range(N):
                        af = A_fac[ix][iu]
                        for iv in range(N):
                            bf = B_fac[iv][iy]
                            val = 0
                            for k in range(n_sig):
                                if af[k] and bf[k]:
                                    val = (val + af[k] * bf[k]) % MOD
                            if val:
                                r_idx = ix * N + iy
                                c_idx = iu * N + iv
                                R_mat[r_idx][c_idx] = (R_mat[r_idx][c_idx] + val) % MOD
                                C_mat[ix * N + iu][iy * N + iv] = (C_mat[ix * N + iu][iy * N + iv] + val) % MOD

        for r in range(M):
            for c in range(M):
                total_row[r][c] = (total_row[r][c] + R_mat[r][c]) % MOD

        re = exact_rank_mod(R_mat)
        ce = exact_rank_mod(C_mat)
        r_exact.append(re)
        c_exact.append(ce)
        r_bound.append(rb)
        c_bound.append(cb)
        if re > 0 or ce > 0:
            rho_e = (math.log2(re) + math.log2(ce)) / (4 * lam)
            rho_b = (math.log2(max(1, rb)) + math.log2(max(1, cb))) / (4 * lam)
            print(f"  s={s:3d}: exact (R={re:3d}, C={ce:3d}) rho={rho_e:.4f} | AppB bound (R<={rb:4d}, C<={cb:4d}) rho={rho_b:.4f}")

    # Verify sum_s A_s == h! * [x=v][y=u]
    for ix in range(N):
        for iy in range(N):
            for iu in range(N):
                for iv in range(N):
                    expected = h_fact if (ix == iv and iy == iu) else 0
                    got = total_row[ix * N + iy][iu * N + iv]
                    assert got == expected, f"Mismatch at ({ix},{iy},{iu},{iv}): got {got}, expected {expected}"
    print(f"  [VERIFIED] sum_s A_s == {h}! * [x=v][y=u] mod {MOD}!")
    max_rho_e = max((math.log2(r) + math.log2(c)) / (4 * lam) for r, c in zip(r_exact, c_exact) if r > 0)
    rho_tp, a_tp = tensor_power_rho(r_exact, c_exact, N)
    print(f"  Single-block max exact rho = {max_rho_e:.5f} | Tensor-power rho_tensor = {rho_tp:.5f} (at alpha={a_tp:.2f})")


if __name__ == "__main__":
    for h in [2, 3, 4]:
        analyze_voa(h)
