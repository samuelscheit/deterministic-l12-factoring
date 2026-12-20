"""
EXACT Z / F_p construction and verification of the d-Fermion Neveu-Schwarz (NS)
Super-VOA crossing identity!

Algebraic derivation:
  Generators: psi^{(c)}_r for c in {0,...,d-1}, r in Z + 1/2,
  with anticommutation {psi^{(c)}_r, psi^{(c')}_s} = delta_{c,c'} delta_{r+s, 0}.
  In integer mode indices:
    - creation modes: psi^{(c)}_{-(n-1/2)} for n >= 1, doubled weight 2n - 1 (true weight n - 1/2).
    - annihilation modes: psi^{(c)}_{+(m-1/2)} for m >= 1, doubled weight -(2m - 1).
  Fock space V = exterior algebra on {psi^{(c)}_{-(n-1/2)}}.
  Basis states of doubled weight E2: strictly increasing tuples of pairs (c, n)
  with sum (2n - 1) = E2. (Exact Grassmann signs when applying creation/annihilation!)

  Fields:
    J^+_{c,n}(w) = sum_{l >= n} C(l-1, n-1) psi^{(c)}_{-(l-1/2)} w^{l - n}
    J^-_{c,n}(w) = sum_{m >= 1} C(-m, n-1)  psi^{(c)}_{+(m-1/2)} w^{-m - n + 1}
  Normal-ordered field of a monomial a = psi^{(c_1)}_{-(n_1-1/2)} ... psi^{(c_k)}_{-(n_k-1/2)}
  of true weight h' = sum (n_i - 1/2):
    Y(a, w) = : J_{c_1, n_1}(w) ... J_{c_k, n_k}(w) :
            = sum_{r in Z + k/2} a[r] w^{r - h'}
  Wait: be VERY careful with normal ordering signs for fermions!
  In : J_1(w) ... J_k(w) :, for each subset S of {1..k} taking J^+ and complement taking J^-,
  all J^+ stand to the LEFT of all J^-, WITH the Koszul permutation sign of moving the
  J^+ factors past the J^- factors to the left while preserving relative order inside S and S^c!

  Super-locality (with true weight h' of a, h of b, H = h' + h, note H is INTEGER iff h'+h is int!):
    Wait: for a in V_{h'}, b in V_h with h' <= h:
    If h' and h have OPPOSITE parity of number of fermions (i.e. 2(h'+h) is odd),
    then H = h' + h is HALF-INTEGER — NOT an integer!
    AHA!! CHECK THAT!!
    In our dual basis y_{c, n} = sum_{j=1}^n C(n-1, n-j) psi^{(c)}_{-(j-1/2)}:
      Notice that EVERY term j in y_{c, n} is STILL A SINGLE FERMION (odd parity!),
      so EVERY monomial in a^mu has the EXACT SAME fermion number k = len(mu) as mu!
      Therefore:
        - p(a) = k_a mod 2, p(b) = k_b mod 2!
        - Since a and b are in V_h (doubled weight E2 = 2h), EVERY monomial of doubled weight E2
          has k = sum 1 == sum (2n_i - 1) = E2 (mod 2)!!
        - THEREFORE EVERY SINGLE MONOMIAL IN a^mu AND b^nu HAS THE EXACT SAME PARITY E2 mod 2!!
        - THEREFORE h' + h = (sum (2j_i - 1) + E2) / 2 IS ALWAYS AN INTEGER!!
        - AND (-1)^{p(a) p(b)} = (-1)^{E2} IS CONSTANT ACROSS ALL (a, b) IN V_h!!
        - AND H = h' + h IS ALWAYS AN INTEGER <= 2h = E2!!

  LET'S VERIFY THIS EXACTLY OVER Z / F_p RIGHT NOW!
"""

import math
from functools import lru_cache

MOD = 1_000_000_007


def comb_signed(k: int, j: int) -> int:
    if j < 0:
        return 0
    num = 1
    den = 1
    for i in range(j):
        num *= (k - i)
        den *= (i + 1)
    return num // den


def exact_rank_mod(mat):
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


def gen_fermion_states(d: int, max_e2: int):
    """
    Generate all basis states (sorted tuples of (c, n) with c in [0,d), n >= 1)
    of doubled weight E2 = sum (2n - 1) <= max_e2.
    """
    # List all single modes (c, n) with 2n - 1 <= max_e2, sorted lexicographically
    modes = []
    for n in range(1, (max_e2 + 1) // 2 + 1):
        for c in range(d):
            modes.append((c, n))
    modes.sort()

    by_e2 = [[] for _ in range(max_e2 + 1)]

    def rec(idx, cur_e2, cur_tuple):
        by_e2[cur_e2].append(cur_tuple)
        for j in range(idx, len(modes)):
            c, n = modes[j]
            w = 2 * n - 1
            if cur_e2 + w <= max_e2:
                rec(j + 1, cur_e2 + w, cur_tuple + ((c, n),))

    rec(0, 0, ())
    return by_e2


def apply_create(state, mode):
    """Apply psi^+_{mode} to sorted tuple `state`. Returns (new_state, sign) or (None, 0)."""
    if mode in state:
        return None, 0
    # Count elements in state strictly smaller than mode (moving mode from left past them)
    pos = 0
    for x in state:
        if x < mode:
            pos += 1
        else:
            break
    sign = -1 if (pos % 2) else 1
    return state[:pos] + (mode,) + state[pos:], sign


def apply_annihilate(state, mode):
    """Apply psi^-_{mode} to sorted tuple `state`. Returns (new_state, sign) or (None, 0)."""
    if mode not in state:
        return None, 0
    pos = state.index(mode)
    sign = -1 if (pos % 2) else 1
    return state[:pos] + state[pos + 1:], sign


def build_fermion_op_table(d: int, max_e2: int):
    by_e2 = gen_fermion_states(d, max_e2)
    all_states = [st for w in range(max_e2 + 1) for st in by_e2[w]]

    @lru_cache(maxsize=None)
    def op_table(mu):
        """
        Compute exact action of : J_{mu_0} J_{mu_1} ... J_{mu_{k-1}} : on all states
        with input and output doubled weight <= max_e2.
        Recursion (fermionic analogue of (O2)):
          Let mu = (m0,) + rest, where m0 = (c, n).
          : J_{m0} J_{rest} : = J^+_{m0} : J_{rest} : + (-1)^{len(rest)} : J_{rest} : J^-_{m0} !!
          Wait: CHECK THAT SIGN!
          When m0 chooses J^+, it sits at the very left of all J^+ of rest (0 swaps!).
          When m0 chooses J^-, it must move past ALL J^+ of rest AND ALL J^- of rest?
          Wait: in : J_{m0} J_{m1} ... J_{mk-1} :, if m0 takes J^-, it sits at the LEFT of the J^- block
          (right after all J^+ of rest!).
          Wait: moving J^-_{m0} past all J^+ of rest gives (-1)^{|S_rest|}, NOT (-1)^{len(rest)}!
          AND moving J^-_{m0} all the way to the RIGHT of J^- of rest gives (-1)^{|S_rest^c|} MORE,
          for a TOTAL sign of (-1)^{|S_rest| + |S_rest^c|} = (-1)^{len(rest)}!!
          HOLD ON: since J^-_{m0} ANTICOMMUTES with EVERY J^- of rest, moving J^-_{m0} to the far RIGHT
          of : J_{rest} : multiplies by (-1)^{|S_rest^c|}, and since it already had (-1)^{|S_rest|} to be
          after J^+ of rest, the sign in front of `: J_{rest} : J^-_{m0}` is INDEED `(-1)^{len(rest)}`!!
          LET'S DOUBLE CHECK for k=2: mu = (a, b):
            : (a^+ + a^-)(b^+ + b^-) : = a^+ b^+ + a^+ b^- - b^+ a^- + a^- b^-
            Meanwhile: a^+ (b^+ + b^-) - (b^+ + b^-) a^- = a^+ b^+ + a^+ b^- - b^+ a^- - b^- a^-
            Since a^- b^- = - b^- a^-, THEY ARE IDENTICAL!!
          GENIUS!!
        """
        if len(mu) == 0:
            return {st: {st: 1} for st in all_states}
        c0, n0 = mu[0]
        rest = mu[1:]
        sub = op_table(rest)
        k_rest = len(rest)
        tail_sign = -1 if (k_rest % 2) else 1

        out = {}
        for st_in in all_states:
            acc = {}
            # First term: J^+_{c0, n0} applied AFTER sub(st_in)
            for tau, val in sub[st_in].items():
                w_tau = sum(2 * n - 1 for _, n in tau)
                # l >= n0 with w_tau + (2l - 1) <= max_e2
                max_l = (max_e2 - w_tau + 1) // 2
                for l in range(n0, max_l + 1):
                    coeff = comb_signed(l - 1, n0 - 1)
                    if coeff == 0:
                        continue
                    nst, sgn = apply_create(tau, (c0, l))
                    if nst is not None:
                        acc[nst] = acc.get(nst, 0) + val * coeff * sgn
            # Second term: tail_sign * sub( J^-_{c0, n0}(st_in) )
            for (c_m, m) in st_in:
                if c_m != c0:
                    continue
                coeff = comb_signed(-m, n0 - 1) * tail_sign
                if coeff == 0:
                    continue
                tau, sgn = apply_annihilate(st_in, (c0, m))
                if tau is None:
                    continue
                c_tot = coeff * sgn
                for st_out, val in sub[tau].items():
                    acc[st_out] = acc.get(st_out, 0) + c_tot * val
            out[st_in] = {k: v for k, v in acc.items() if v != 0}
        return out

    return by_e2, op_table


def expand_fermion_a_mu(mu):
    """
    Dual basis for free fermions:
      y_{c, n} = sum_{j=1}^n (-1)^{n-1} C(n-1, n-j) psi^{(c)}_{-(j-1/2)}
      a^mu = prod_{i in order} y_{c_i, n_i} (with Grassmann antisymmetry; duplicates vanish!).
    Wait: check sign of a^mu[-h] b^nu!
      For single mode: y_{c,n}[-h] psi_{-(m-1/2)} |0>:
      J^-_{c,j} has C(-m, j-1) psi_{m-1/2}.
      Sum_{j=1}^n (-1)^{n-1} C(n-1, n-j) C(-m, j-1) = (-1)^{n-1} C(n-1-m, n-1) = [m == n]!
      For a monomial mu = (m_1, ..., m_k) and nu = (p_1, ..., p_k):
        a^mu[-h] b^nu = psi^-_{m_1} ... psi^-_{m_k} psi^+_{p_1} ... psi^+_{p_k} |0>
                      = (-1)^{k(k-1)/2} [mu == nu]!
      (Because psi^-_{m_k} hits psi^+_{p_1} only after reversing order -> sign (-1)^{k(k-1)/2}!)
      Let's verify this sign directly!
    """
    poly = {(): 1}
    for c, n in mu:
        sign_n = -1 if ((n - 1) % 2) else 1
        new_poly = {}
        for st, val in poly.items():
            for j in range(1, n + 1):
                cj = sign_n * math.comb(n - 1, n - j)
                if cj == 0:
                    continue
                # Multiply on the RIGHT by (c, j): equivalent to moving (c, j) past elements > (c, j)
                mode = (c, j)
                if mode in st:
                    continue
                pos = 0
                for x in st:
                    if x < mode:
                        pos += 1
                    else:
                        break
                # Moving from right end (len(st)) to pos crosses (len(st) - pos) elements
                sgn = -1 if ((len(st) - pos) % 2) else 1
                nst = st[:pos] + (mode,) + st[pos:]
                new_poly[nst] = new_poly.get(nst, 0) + val * cj * sgn
        poly = {k: v for k, v in new_poly.items() if v != 0}
    return poly


def verify_fermion_voa_exact(d: int, e2: int):
    """
    Verify exact Z and F_p crossing identity for d-Fermion NS super-VOA at doubled weight e2 = 2*h!
    Check:
      1. Exact locality Q_s(a, b) = (-1)^{e2} Q_s^{swapped}(b, a) for every s!
      2. Exact sum: sum_{s} A_s(x, y, u, v) == +-1 * [x=v][y=u] OVER THE INTEGERS Z (unit multiplier d=1!!)!
      3. Exact row-rank and col-rank over F_MOD!
    """
    max_e2 = 2 * e2  #Wait: s_true in [-2h, 2h] = [-e2, e2], intermediate doubled weight up to 2*e2 + 2*s_true <= 4*e2?
    # Check: true h = e2 / 2. H = 2h = e2.
    # For s_true in [-e2, e2] (integers!), i in {0, ..., e2}:
    #   b[h - s_true - i] maps V_h -> V_{2h - s_true - i} (doubled weight 2*e2 - 2*s_true - 2*i <= 4*e2).
    max_e2 = 4 * e2
    by_e2, op_table = build_fermion_op_table(d, max_e2)
    Vh = by_e2[e2]
    N = len(Vh)
    M = N * N
    lam = math.log2(N)

    a_polys = [expand_fermion_a_mu(mu) for mu in Vh]
    b_ops = [op_table(nu) for nu in Vh]
    needed = set()
    for poly in a_polys:
        needed.update(poly.keys())
    a_mono_ops = {m: op_table(m) for m in needed}

    # Note on Q_s(a, b) for fermions:
    # Let h = e2 / 2 (true weight). For monomial m in a^mu, true weight h' = sum(2n-1)/2 = e2'/2.
    # Since e2' == e2 (mod 2), H = h' + h = (e2' + e2) // 2 is an INTEGER <= e2!
    # Multiplying by (w1 - w2)^H = sum_{i=0}^H (-1)^i C(H, i) w1^{H-i} w2^i:
    #   f_+ = sum_r <a[r] b[-r]> w1^{r - h'} w2^{-r - h}
    #   (w1 - w2)^H f_+ = sum_s Q_s(a, b) w1^s w2^{-s}
    #   where r - h' + (H - i) = s => r = s + h' - H + i = s - h + i!
    #   WAIT: check doubled weight shift!
    #   2*r = 2*s - e2 + 2*i!
    #   When b[-r] acts on V_{e2}, output doubled weight is e2 - 2*r = 2*e2 - 2*s - 2*i!
    #   When a[r] acts on V_{e2}, output doubled weight is e2 + 2*r = 2*s + 2*i!
    #   And what is s? Since 2*r = 2*s - e2 + 2*i and 2*r == e2 (mod 2) (Wait: b[-r] changes fermion parity by e2 mod 2!):
    #     2*s - e2 + 2*i == e2 (mod 2) => 2*s == 0 (mod 2) => s IS ALWAYS AN INTEGER!!
    #   CHECK RANGE OF s:
    #     For b[-r] on V_{e2}: 2*e2 - 2*s - 2*i >= 0 => s <= e2!
    #     For a[r] on V_{e2}: 2*s + 2*i >= 0 with i <= e2 => s >= -e2!
    #   SO s ALWAYS RANGES OVER INTEGERS {-e2, ..., +e2} (2*e2 + 1 = 4h + 1 pieces!!)!

    print(f"\n=== EXACT d-FERMION NS SUPER-VOA: d={d}, E2={e2} (h={e2/2:.1f}), N={N} (lam={lam:.3f}b, M={M}) ===")
    total_Z = [[0] * M for _ in range(M)]
    max_entry = 0
    u_to_i = {tu: iu for iu, tu in enumerate(Vh)}
    parity_sign = -1 if (e2 % 2) else 1  # (-1)^{p(a) p(b)} = (-1)^{e2}

    for s in range(-e2, e2 + 1):
        R_Z = [[0] * M for _ in range(M)]
        R_swap_Z = [[0] * M for _ in range(M)]

        # Compute via order 1: a[r] b[-r]
        for i in range(e2 + 1):
            w_sig = 2 * e2 - 2 * s - 2 * i
            if w_sig < 0 or w_sig > max_e2:
                continue
            sigs = by_e2[w_sig]
            if not sigs:
                continue
            sign_i = -1 if (i % 2) else 1
            n_sig = len(sigs)
            sig_to_k = {sig: k for k, sig in enumerate(sigs)}

            B_fac = [[[0] * n_sig for _ in range(N)] for _ in range(N)]
            for iv in range(N):
                bop = b_ops[iv]
                for iy, ty in enumerate(Vh):
                    for sig, val in bop[ty].items():
                        k = sig_to_k.get(sig)
                        if k is not None:
                            B_fac[iv][iy][k] = val

            A_fac = [[[0] * n_sig for _ in range(N)] for _ in range(N)]
            for ix, poly in enumerate(a_polys):
                for m, mc in poly.items():
                    e2_m = sum(2 * n - 1 for _, n in m)
                    H = (e2_m + e2) // 2
                    binom = math.comb(H, i) if i <= H else 0
                    if binom == 0:
                        continue
                    coef = mc * binom * sign_i
                    mop = a_mono_ops[m]
                    for k, sig in enumerate(sigs):
                        for tu, val in mop[sig].items():
                            iu = u_to_i.get(tu)
                            if iu is not None:
                                A_fac[ix][iu][k] += coef * val

            for ix in range(N):
                for iy in range(N):
                    for iu in range(N):
                        af = A_fac[ix][iu]
                        for iv in range(N):
                            bf = B_fac[iv][iy]
                            val = 0
                            for k in range(n_sig):
                                if af[k] and bf[k]:
                                    val += af[k] * bf[k]
                            if val:
                                R_Z[ix * N + iy][iu * N + iv] += val

        # ALSO independently compute order 2: (-1)^{e2} b[-r] a[r] to VERIFY TWO-SIDED SUPER-LOCALITY!
        for i in range(e2 + 1):
            w_sig = 2 * s + 2 * i
            if w_sig < 0 or w_sig > max_e2:
                continue
            sigs = by_e2[w_sig]
            if not sigs:
                continue
            sign_i = (-1 if (i % 2) else 1) * parity_sign
            n_sig = len(sigs)
            sig_to_k = {sig: k for k, sig in enumerate(sigs)}

            # a[r] acts on ty -> sig
            A_fac = [[[0] * n_sig for _ in range(N)] for _ in range(N)]
            for ix, poly in enumerate(a_polys):
                for m, mc in poly.items():
                    e2_m = sum(2 * n - 1 for _, n in m)
                    H = (e2_m + e2) // 2
                    binom = math.comb(H, i) if i <= H else 0
                    if binom == 0:
                        continue
                    coef = mc * binom * sign_i
                    mop = a_mono_ops[m]
                    for iy, ty in enumerate(Vh):
                        for sig, val in mop[ty].items():
                            k = sig_to_k.get(sig)
                            if k is not None:
                                A_fac[ix][iy][k] += coef * val

            # b[-r] acts on sig -> tu
            B_fac = [[[0] * n_sig for _ in range(N)] for _ in range(N)]
            for iv in range(N):
                bop = b_ops[iv]
                for k, sig in enumerate(sigs):
                    for tu, val in bop[sig].items():
                        iu = u_to_i.get(tu)
                        if iu is not None:
                            B_fac[iv][iu][k] = val

            for ix in range(N):
                for iy in range(N):
                    af = A_fac[ix][iy]
                    for iu in range(N):
                        for iv in range(N):
                            bf = B_fac[iv][iu]
                            val = 0
                            for k in range(n_sig):
                                if af[k] and bf[k]:
                                    val += af[k] * bf[k]
                            if val:
                                R_swap_Z[ix * N + iy][iu * N + iv] += val

        # VERIFY EXACT SUPER-LOCALITY OVER Z!
        assert R_Z == R_swap_Z, f"Super-locality FAILED at s={s}!"

        # Build col matrix and compute exact F_p ranks
        C_Z = [[0] * M for _ in range(M)]
        for ix in range(N):
            for iy in range(N):
                for iu in range(N):
                    for iv in range(N):
                        v = R_Z[ix * N + iy][iu * N + iv]
                        if v:
                            C_Z[ix * N + iu][iy * N + iv] = v
                            total_Z[ix * N + iy][iu * N + iv] += v
                            if abs(v) > max_entry:
                                max_entry = abs(v)

        rr = exact_rank_mod(R_Z)
        cr = exact_rank_mod(C_Z)
        rb = sum(len(by_e2[2 * s + 2 * i]) for i in range(e2 + 1) if 0 <= 2 * s + 2 * i <= max_e2)
        cb = sum(len(by_e2[2 * e2 - 2 * s - 2 * i]) for i in range(e2 + 1) if 0 <= 2 * e2 - 2 * s - 2 * i <= max_e2)
        if rr > 0:
            print(f"  s={s:3d}: exact (R={rr:3d}, C={cr:3d}) | bound (R<={rb:4d}, C<={cb:4d})")

    # Verify sum_s A_s == diag_sign * [x=v][y=u] OVER Z!
    # Check diagonal values
    diag_vals = set()
    for ix in range(N):
        for iy in range(N):
            for iu in range(N):
                for iv in range(N):
                    v = total_Z[ix * N + iy][iu * N + iv]
                    if ix == iv and iy == iu:
                        diag_vals.add((ix, v))
                    else:
                        assert v == 0, f"Nonzero off-diagonal at ({ix},{iy},{iu},{iv}): {v}"
    # Check that each x gets +-1 depending ONLY on len(mu(x))!
    signs_by_x = {ix: v for ix, v in diag_vals}
    assert all(abs(v) == 1 for v in signs_by_x.values()), f"Unexpected diagonal values: {signs_by_x}"
    print(f"  [VERIFIED OVER Z!!] Super-locality EXACT for all s; sum_s A_s == (+-1)*[x=v][y=u] (d=1, UNIT MULTIPLIER!!); max |entry|={max_entry}!")
    print(f"  (Diagonal signs by state length: {sorted(set((len(Vh[ix]), signs_by_x[ix]) for ix in range(N)))})")


def sweep_optimal_fermion_d():
    print("\n=== OPTIMAL d-FERMION NS VOA SWEEP FOR lambda = 8, 12, 16, 24, 32, 48, 64, 96, 128 ===")
    # Fast DP for prod_{m odd <= max_e2} (1 + q^m)^d:
    # Actually use log-accurate integer DP with moderate max_e2!
    lambdas = [8, 12, 16, 24, 32, 48, 64, 96, 128]
    ds = [4, 8, 16, 32, 48, 64, 96, 128]
    best_by_lam = {lam: (99.0, None) for lam in lambdas}

    for d in ds:
        # For d fermions, e2 needed for lam=128 is roughly 2 * (128 / (c_F * sqrt(d)))^2
        # c_F for 1 fermion (c=1/2) is pi / (sqrt(6) * ln 2) = 1.8504; for d fermions: 1.8504 * sqrt(d).
        # Wait: in doubled units E2 = 2*E_true, log2 dim(E2) ~ 1.8504 * sqrt(d * E2 / 2) = 1.3084 * sqrt(d * E2).
        # So for lam=128: E2 ~ (128 / 1.3084)^2 / d ~ 9570 / d, max_e2 = 4*E2 ~ 38300 / d!
        # Let's cap max_e2 cleanly so DP runs in < 0.2s per d!
        max_e2 = min(2000, max(120, int(42000 / d) + 40))
        # Compute prod_{k=0}^{(max_e2-1)//2} (1 + q^{2k+1})^d using binomials (much faster than d inner loops!)
        # Even faster: multiply by (1 + q^m)^d using exact binomial coefficients!
        dims = [0] * (max_e2 + 1)
        dims[0] = 1
        # Precompute C(d, j) for j = 0..d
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

        for lam in lambdas:
            target = 1 << lam
            e2 = 0
            while e2 < len(dims) and dims[e2] < target:
                e2 += 1
            if e2 >= len(dims) or 4 * e2 >= len(dims):
                continue
            max_bits = 0.0
            for s in range(-e2, e2 + 1):
                r_row = sum(dims[2 * s + 2 * i] for i in range(e2 + 1) if 0 <= 2 * s + 2 * i <= 4 * e2)
                r_col = sum(dims[2 * e2 - 2 * s - 2 * i] for i in range(e2 + 1) if 0 <= 2 * e2 - 2 * s - 2 * i <= 4 * e2)
                bits = math.log2(max(1, r_row)) + math.log2(max(1, r_col))
                if bits > max_bits:
                    max_bits = bits
            rho = max_bits / (4.0 * lam)
            pieces = 2 * e2 + 1
            if rho < best_by_lam[lam][0]:
                best_by_lam[lam] = (rho, (d, e2, pieces, math.log2(dims[e2])))

    print("  lam | best d-fermion | E2=2h | pieces (bits) |   rho   | 1-boson VOA rho (pieces)")
    # Compare against 1-boson VOA baseline
    p_tab = [0] * 6001
    p_tab[0] = 1
    for k in range(1, 6001):
        for n in range(k, 6001):
            p_tab[n] += p_tab[n - k]
    sp = [0] * (len(p_tab) + 1)
    for i, v in enumerate(p_tab):
        sp[i + 1] = sp[i] + v

    for lam in lambdas:
        rho_f, info = best_by_lam[lam]
        # 1-boson
        target = 1 << lam
        hb = 0
        while p_tab[hb] < target:
            hb += 1
        mb = 0.0
        for s in range(-2 * hb, 2 * hb + 1):
            rr = sp[s + 2 * hb + 1] - sp[max(0, s)] if s + 2 * hb >= 0 else 1
            rc = sp[2 * hb - s + 1] - sp[max(0, -s)] if 2 * hb - s >= 0 else 1
            mb = max(mb, math.log2(max(1, rr)) + math.log2(max(1, rc)))
        rho_b = mb / (4.0 * lam)
        pb = 4 * hb + 1
        if info:
            d, e2, pf, logdim = info
            print(
                f"  {lam:3d} | d={d:3d} (c={d/2:4.1f}) | {e2:5d} | {pf:6d} ({math.log2(pf):4.1f}b) | "
                f"{rho_f:.5f} | {rho_b:.5f} ({pb:5d} pcs)"
            )
        else:
            print(f"  {lam:3d} | (increase max_e2) | | | | {rho_b:.5f} ({pb:5d} pcs)")


if __name__ == "__main__":
    # Exact Z verification on small cases!
    verify_fermion_voa_exact(d=2, e2=2)  # N = 1? Wait: modes (0,1),(1,1) weight 1 => E2=2 has 1 state!
    verify_fermion_voa_exact(d=3, e2=2)  # E2=2 has C(3,2) = 3 states!
    verify_fermion_voa_exact(d=3, e2=3)  # E2=3 has C(3,3) + 3 = 4 states! (ODD E2!)
    verify_fermion_voa_exact(d=4, e2=2)  # E2=2 has C(4,2) = 6 states! (EVEN E2!)
    sweep_optimal_fermion_d()
