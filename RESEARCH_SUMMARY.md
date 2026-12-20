# Integer Factorization & Tensor-Crossing Research Summary

A self-contained guide to everything we discovered, built, proved, and ruled out across **tensor-network crossing contraction** (Doors A & B) and **deterministic number-theoretic / geometric factoring** (Door C).

---

## 1. The Big Picture

Given an $n$-bit composite integer $N = p \cdot q$ (balanced: $p, q \approx \sqrt{N} = 2^{0.50n}$), how fast can we find $p$ **deterministically** (no randomness, no unproven heuristics)?

| Method | Deterministic Complexity | Practical Crossover? |
| :--- | :--- | :--- |
| Trial division | $O(N^{1/2}) = 2^{0.500n}$ | Immediate |
| Lehman (1974) | $O(N^{1/3}) = 2^{0.333n}$ | Practical |
| Pollard–Strassen (1976) | $\tilde{O}(N^{1/4}) = 2^{0.250n}$ | Practical |
| Harvey–Hittmeir (2021) | $\tilde{O}(N^{1/5}) = 2^{0.200n}$ | Practical |
| **Our Dual Harvey (Door C)** | **$\tilde{O}(N^{1/5})$ (purely $\ell$-adic, zero $\sqrt{\cdot}$)** | **Practical (verified to 44b)** |
| **Our Product-Tree $\ell$-adic (Door C)** | **$\tilde{O}(N^{1/6})$ (conditional on Mertens prime density)** | **Practical (56-bit in 20 ms in Python)** |
| Rudich–Rousseau `MulNet` + ETH engine (Oct 2026) | $2^{O(n/\sqrt{\log n})}$ (unconditional) | Galactic ($n \sim 2^{17{,}690{,}000}$ bits) |
| **Our Checkerboard $K_{A,A}$ + $d$-Fermion NS + VE** | **$2^{O(n/\sqrt{\log n})}$ (3 levels to beat $2^{0.50n}$)** | Direct-grid $n \sim 2^{45}\text{–}2^{47}$ bits |

We split the attack into three doors:
- **Door A (Network side):** Shrink the total shared wire bits $S$ of a factoring tensor network.
- **Door B (Algebra side):** Shrink the crossing-contraction ratio $\rho$ below Heisenberg VOA's $1/\sqrt{2} \approx 0.7071$.
- **Door C (Number theory & geometry side):** Push deterministic factoring past $O(N^{1/5})$ at real-world bit-lengths.

---

## 2. How Tensor-Network Crossing Contraction Works

Represent "$p \cdot q = N$" as a graph of local check nodes connected by wires carrying a total of **$S$** shared bits. Summing the product of all node checks over all $2^S$ wire settings counts divisors in a target range, so binary search finds $p$ in $n$ calls.

1. **Brute force (baseline):** Try all $2^S$ wire settings $\implies$ time $2^{1.00\,S}$.
2. **Cutwidth / Vertex Elimination (VE) — our level-0 speedup:** Absorb vertices one by one. At the halfway point, only half the wires cross the boundary between processed and unprocessed nodes, cutting the base cost in half to **$2^{0.50\,S}$** with zero fast matrix multiplication.
3. **Crossing Contraction (Oct 2026 ETH engine):** Rewrite a $2 \times 2$ wire crossing $[x=v][y=u]$ as a **signed sum of pieces** (using negative weights so wrong answers cancel), where each piece is cheap horizontally *or* cheap vertically:
   - **Octonions** (8-square identity): shrinks wire count by $\rho = 11/12 \approx 0.9167$.
   - **Heisenberg VOA** (1D integer partitions $p(E) \sim e^{c\sqrt{E}}$): concavity of $\sqrt{E}$ shrinks wire count by $\rho = 1/\sqrt{2} \approx 0.7071$.

Combining **1 level of VOA crossing** ($\times 1/\sqrt{2}$) with **Cutwidth VE** ($\times 1/2$) gives:

$$T_1 = 2^{\frac{1}{2\sqrt{2}} S} = 2^{\mathbf{0.3536\,S}}.$$

Beating trial division ($2^{0.50n}$) in **1 single level** therefore required **$S/n < \sqrt{2} \approx 1.4142$** (whereas `MulNet` had $S/n \approx 20\text{–}80$).

---

## 3. Door A — Network Compression ($80n \to 2n$) and Hard Lower Bounds

### Breakthrough: The $S = (2.00 + o(1))n$ Checkerboard $K_{A,A}$ Network
Rudich–Rousseau's [MulNet.lean](scratch/MulNet.lean) spent $S = 20n\text{–}80n$ across a 5-layer Bailey FFT (zero-padding, digit-width doubling, inverse FFT, carry layer). We eliminated all four by building a **2-layer complete bipartite network $K_{A,A}$** using **signed pseudo-Mersenne CRT moduli** $M_k = 2^{dA} - \alpha_k$ ($\alpha_k \in \{\pm 1, \pm 3, \pm 5, \dots\}$, $\prod_{k=0}^{A-1} M_k > N$):
- Each input node folds its digits of $p$ and $q$ via $2^{dA} \equiv \alpha_k \pmod{M_k}$ into tiny messages with zero carries and zero padding; each check node verifies $p \cdot q \equiv N \pmod{M_k}$.
- Total wire bits: **$S = (2.00 + o(1))n$** ($1.00n$ for $p$'s residues + $1.00n$ for $q$'s residues) — **10×–40× smaller** than `MulNet`.
- Placing input and check nodes on a $g \times g$ **checkerboard** pairs 100% of diagonal wires into symmetric crossing rectangles with zero wasted padding.
- This drops the crossing depth needed to beat $2^{0.50n}$ from **15 levels** (`MulNet`) down to **3 levels** (and **5 levels** to beat $N^{1/5}$).

### Sharp Obstructions Proved (Why $S < 1.414n$ Is Blocked)
Across *all* tensor networks with arbitrary topology, complex/signed weights, holographic basis changes, and $o(n)$ input bits per vertex:

| Target Tensor | Exact Cut-Rank Floor (over $\mathbb{C}$) | Implied $S/n$ Floor | Status |
| :--- | :--- | :--- | :--- |
| **CRT Range Check** $\mathbf{1}[\operatorname{CRT}_M(Q) < 2^{n/2}]$ (exact or $\epsilon \le 2^{-n/4}$ smooth/Fourier) | $\frac{1}{2}n - O(1)$ | $S_{\text{range}} \ge (1 - \frac{1}{A})n$ | **Blocked & tight** |
| **Tier 1:** $T(p,q,N) = \mathbf{1}[pq = N]$ | $n - O(1)$ (Schur–Frobenius) | **$S \ge (2.00 - o(1))n$** | **Checkerboard $K_{A,A}$ is optimal** |
| **Tier 2:** $D(p,N) = \mathbf{1}[p\mid N \wedge N/p < 2^{n/2}]$ (no $q$) | $\frac{3}{4}n - o(n)$ ($504/504$ at $n=12$) | **$S \ge 1.50n$** (snaps to **$2.00n$** for $d_{\max} < 0.5n$) | **Blocked** ($1.50 > 1.414$) |
| **Tier 3:** Closed scalar $d(N)$ or $C_{\text{bal}}(N)$ (single-read $N$) | $\frac{1}{2}n - O(A)$ ($d(N) \equiv \mathbf{1}[N=\square] \pmod 2$) | **$S \ge (1.00 - o(1))n$** | **Kills plain cutwidth** ($S < 1.00n$) |

- **Discontinuous Jump in Tier 2:** We built an exact $S = 1.50n$ triangle network for $D(p,N)$ ($0$ false positives up to $N=410027$), but it requires a hub of degree $d_{\max} = 1.00n$. Subdividing any corner to $B \ge 2$ nodes ($d_{\max} < 0.50n$) exposes CRT basis-conversion cuts that snap $S$ discontinuously back to **$2.00n$**.
- **Entropy-Aware Contraction Phase Transition ($s = 1.50$):** Exploiting $K_{A,A}$'s low left-side entropy cuts uncompressed ($1.00n \to 0.875n$) and 1-level Octonion ($0.9167n \to 0.8636n$) contraction, but gives **zero** gain at 1-level Heisenberg VOA ($s = \sqrt{2} < 1.50$, stuck at $0.7071n$).
- **Empirical $K_4$ Loop-Rank Gap & $\mathbb{Z}/N\mathbb{Z}$ Scalars:** Every explicit $\mathbb{Z}/N\mathbb{Z}$ factor-detecting scalar either fails to factor ($\sum a^{x^2} \bmod N$), blows up to $S = \Omega(n^2)$ (Euler finite-difference factorial $L! \bmod N$), or hits $S \ge 1.00n$ with a $2\times$ loop-rank gap on $K_4$ ($D = 4, S = 1.50n$ at $n = 8$).

---

## 4. Door B — Crossing Ratio ($\rho < 1/\sqrt{2}$) and Multi-Fermion Super-VOAs

### Sharp Obstructions Proved
1. **2-Way $\rho^{(2)} = 1/\sqrt{2}$ Is Unbreakable:** Combining our bridge theorem $P_{\mathbb{F}}(N) \le k N^{2\rho}$ with two November 2026 results — OpenAI's *Euclidean geometry in the asymptotic spectrum of tensors* (Nov 24, 2026) and Suvrit Sra's *Euclidean Tensor Prices and Sharp Multiquadratic Composition Bounds* (`hexagon:2611.01066v1`, Nov 25, 2026) — pins the exact partial-transpose rank of $I_N^{\otimes 2}$ at $N^{\sqrt{2} \pm o(1)}$ over every field (even border rank), locking every 2-way crossing at **$\rho^{(2)} \ge 1/\sqrt{2}$**.
2. **Exact Growth-Law Correction:** For any graded two-sided operator algebra with $\log_2 \dim V_{\le E} \sim c E^\alpha$, enforcing $\sum R_s \ge N^2$ gives $\rho_{\min}(\alpha) = 2^{-\alpha}$ for $\alpha \in (0, 1]$, reversing Appendix H's heuristic for $\alpha < 1/2$ (sub-$\sqrt{E}$ / polynomial-growth spaces are strictly *worse* than $1/\sqrt{2}$).
3. **3-Way / 3D Crossings Locked in VOA & 2D CFT:**
   - Every multi-point 1D VOA / super-VOA correlator (bosonic, fermionic, multi-sector, vacuum or state-based) is unconditionally locked at **$\rho \ge 1/\sqrt{2}$** ($\ge \sqrt{5}/3 = 0.7454$ on $T_3$, $\ge \sqrt{10}/4 = 0.7906$ on $T_{\mathrm{cube}}$).
   - 2D CFT 4-point $s/t/u$-channel crossing requires $a + b + c \ge 2D$, locking it at **$\rho \ge \sqrt{2/3} \approx 0.8165$**.
4. **Level-0 FMM Threshold ($\omega < 2.25$):** Exact branch-decomposition DP on dense cliques $K_K$ proves neither Strassen ($\omega = 2.8074$) nor current rectangular FMM ($\omega = 2.3716$) beats Cutwidth VE ($e_0 = 0.5000$); beating $0.50$ requires $\omega < 2.25$.

### Breakthroughs Achieved
- **$d$-Fermion Neveu–Schwarz (NS) Super-VOA (Unit Multiplier $d = 1$):** Verified over $\mathbb{Z}$ and $\mathbb{F}_p$, eliminating the giant $h!$ multiplier completely (tiny integer entries) and cutting piece counts by **18×–26×** vs. 1-boson Heisenberg VOA:
  - $\lambda = 32\text{b}$: $\rho = \mathbf{0.7480}$ (**35 pieces**) vs. $0.8142$ (513 pieces).
  - $\lambda = 128\text{b}$: $\rho = \mathbf{0.7215}$ (**223 pieces**) vs. $0.7461$ (5,837 pieces).
  - $\lambda = 256\text{b}$: $\rho = \mathbf{0.7163}$ (**849 pieces**).
- **Fixed-Block Record:** A commuting 4-piece signed **Octonion + Brauer** identity on $N = 8$ has exact $\mathbb{F}_p$ ranks `[(1,64), (8,29), (29,8), (64,1)]` ($\rho_{\text{single}} = 0.6548$) and exact eigenspace tensor-power **$\rho_{\mathrm{eig}} = 0.86232$** (beating Octonions $0.9006$ and 2/3-piece Brauer $0.8962 / 0.8860$).
- **Exact Direct-Grid Crossovers on $S = 2n$ Checkerboard $K_{A,A}$:**
  - **2-level (ideal $\omega = 2$ only):** $n_{\min} \approx 2^{34.3}$ bits ($0.4933n$).
  - **3-level (unconditional):** $n_{\min} \approx 2^{44.9}$ (current rect-FMM), $2^{46.4}$ (Strassen), $2^{46.9}$ (pure Cutwidth VE) — slashing `MulNet`'s $2^{262{,}000}$ direct-grid crossover dramatically, though still beyond practical hardware.

### Round 3 — $CW_q$ / Laser-Method Obstruction vs. Asymmetric Mixed-Cut Breakthrough
Independent cross-check between Door B (`gemini-4-neon`, [door-b-cw-3way-crossing.py](scratch/door-b-cw-3way-crossing.py)) and Ahorn (`gpt-6.3-astra` persistent) resolved 3-way crossing completely:

- **Why $CW_q$, $CW_q^{\otimes 2}$, and Schönhage's $\tau$-theorem fail:** Matrix multiplication compresses $[N^2, N^3]$ down toward flattening rank $N^2$, whereas tensor crossing already starts at the flattening rank. Every rank-1 border-rank laser host restricting to $\bigoplus T_{\mathrm{cube}}(N_0)$ obeys $\rho^{(3)} \ge 1.00000$ unconditionally ($CW_6 \to 1.11600$, $CW_6^{\otimes 2} \to \ge 1.11624$); even the 3-party $\langle N, N, N \rangle$ CW slice-rank barrier locks $\omega_{\text{via }CW_q} \ge 2.16805 \implies \rho_{\text{via CW}} \ge 0.72268 > 1/\sqrt{2}$. Higher-order cube $CW_q^{(4)}, CW_q^{(8)}$ have exact $\mathbb{Q}[\varepsilon]$ border rank $q+2$ and local-projection floor $q \le \underline{P} \le \underline{G} \le q+2$.
- **Exact Dichotomy — Worst-Cut vs. Mixed-Bipartition 3-Way Crossing:**
  - **Worst-cut simultaneous floor (Door B, under `EP`):** Merging opposite cube corners reduces $(X, Y)$ to $\mathrm{Cross}_{N^2}$, locking **$\rho_{\max}^{(3)}(T_{\mathrm{cube}}) \ge 1/\sqrt{2} = 0.70711$** and **$\rho_{\max}^{(3)}(T_3) \ge \sqrt{5}/3 = 0.74536$** (invariant under cyclic tensor powers).
  - **Mixed-bipartition rank $R_{\mathcal{S}}(T) = \min \sum_{s \in \mathcal{S}} \operatorname{rank}_s(T_s)$ breaks $1/\sqrt{2}$ (Ahorn constructive proof over arbitrary fields):** Using Pfaffian Hasse-derivative free-fermion correlators and **asymmetric polynomial CRT interpolation** ($h^2 + v^2 = 2(a^2 + b^2)$):
    - **3 pairs, 3 transversal cuts ($T_3$):** Asymmetric split $(\sqrt{3}, 1)$ + balanced crossing achieves **$R_{\mathcal{S}_3}(T_3) \le N^{2+o(1)} \implies \rho = 2/3 \approx 0.66667 < 1/\sqrt{2}$**, matching the exact Euclidean SDP optimum ($\Phi_3 = 2$).
    - **8-corner cube ($T_{\mathrm{cube}}$, 4 pairs, 3 coordinate cuts):** Telescoping mesh $P = \sum_i (Y_{t_i} - Y_{t_{i-1}})$ balances $\sqrt{8-z}$ against $\sqrt{2z}$ at $z = 8/3$, achieving **$R_{\mathrm{cube}}(N) \le N^{4/\sqrt{3}+o(1)} \implies \rho_{\mathrm{cube}} = 1/\sqrt{3} \approx 0.57735$**, matching the exact Euclidean optimum ($\Phi_{\mathrm{cube}} = 4/\sqrt{3}$).

---

## 5. Door C — Practical Deterministic Factoring: $O(N^{1/3}) \to O(N^{1/4}) \to O(N^{1/5}) \to \mathbf{O(N^{1/6})}$

### 5.1 Three New Elementary $O(N^{1/3})$ Reductions & the $\beta = 2/3$ Law
- **Quadric Hyperbola Projection:** Balanced factoring reduces to 3D point-plane incidence where all $N^{1/4}$ points $P(p_0) = (p_0, q_0, A)$ lie on the hyperbolic paraboloid $2^m Z = XY - N_{\text{lo}}$, projecting planes onto a 2-parameter family of translated hyperbolas $(X + 2^m p_1)(Y + 2^m q_1) = N$ in $\mathbb{R}^2$ ($\to O(N^{1/3+\varepsilon})$ via 2D Matoušek partitioning).
- **Archimedean + 2-adic overlapping-chunk hash join** ($O(N^{1/3})$ time, $O(N^{1/6})$ space) and **2-adic + 3-adic CRT 2D-torus hash join** ($O(N^{1/3})$ time).
- All four non-Strassen $O(N^{1/3})$ methods balance $N^{2\beta - 1}$ cells against $N^{1-\beta}$ box hits uniquely at $\beta = 2/3 \implies N^{1/3}$.

### 5.2 Exact Pairwise-Additive CRT Identity (Rank-2 Zero-Weight Triangle)
Eliminating $q_i = N r_i^{-1} \bmod m_i$ across $g$ coprime moduli ($M_P = \prod m_i > \sqrt{N}$) gives an exact integer identity with **zero higher-order terms**:

$$Q(r_1, \dots, r_g) = \frac{pq - N}{M_P} = \sum_{1 \le i < j \le g} \frac{M_P}{m_i m_j}(\tilde{r}_i \tilde{q}_j + \tilde{r}_j \tilde{q}_i) + \sum_{i=1}^g u_i(r_i) + k_p k_q M_P + k_N = 0.$$

- At $g = 3$, this is a **Zero-Weight Triangle** on sets of size $L = N^{1/6}$ with **rank-2** edge weights.
- **Black-box bounds (independently confirmed by Ahorn `gpt-6.3-astra`):** Arbitrary unary weights satisfy $L^{2-o(1)} \le T_3(L) \le L^{9/4+o(1)}$ ($= N^{3/8+o(1)}$); zero/affine unary weights hit $L^{2+o(1)} = N^{1/3+o(1)}$ (conditionally optimal under 3SUM). No black-box solver can reach $N^{1/4}$ or $N^{1/5}$ without refuting 3SUM.
- **Arithmetic escape ($\tilde{O}(N^{1/4})$):** Exploiting sumset structure breaks $N^{1/3}$ down to **$\tilde{O}(N^{1/4})$** via **CRT-Split Pollard–Strassen** (verified live to 44b) and **poly-space CRT-Split Coppersmith LLL** (verified live up to **95-bit** $N$).

### 5.3 Purely $\ell$-adic Dual Harvey $O(N^{1/5})$ & Universal Hensel–Taylor Conservation
- **New Non-Archimedean $O(N^{1/5})$ Algorithm:** Pick a prime $\ell \approx N^{1/5}$. By Thue's lemma, $\exists\, u, v \le \sqrt{\ell}$ with $\ell \mid (up - vq)$. Squaring gives $(up + vq)^2 \equiv 4uvN \pmod{\ell^2}$ (50% Legendre pruning + 39% coprime pruning, **zero real square roots**). Hensel lifting pins $up + vq = r + \ell^2 j$ ($|j| \le O(N^{1/5})$), and Kronecker subproduct-tree multipoint evaluation of $F(X) = \prod_j (X - a^{\ell^2 j}) \bmod N$ recovers $p$ deterministically in $\tilde{O}(N^{1/5})$ (verified live to 44 bits, empirical slope `0.2004`).
- **Adelic Interpolation ($\theta \in [0, 1/5]$) & Small-Prime Wheel:** Sits at $\theta = 1/5$ of a continuous family where the Adelic Product Formula ($\ell^2/\ell^2 = 1$) strictly conserves $N^{1/5}$, while a 16-adic wheel ($|\text{Im}_{16}| = 2$) cuts work by $1.48\times\text{–}1.57\times$.
- **Universal $\ell$-adic Hensel–Taylor Conservation Theorem ($k/m_{\text{eff}} \le 2$):** Across all smooth functions $s(p)$, all higher-order lifts $\bmod\,\ell^3, \ell^4, \dots$, and all algebraic groups ($\mathbb{G}_m$, Lucas $T_2$, cyclotomics $\Phi_3/\Phi_4$, CM elliptic curves $E/\mathbb{Z}[i]$, class group $\operatorname{Cl}(-4N)$), no single-modulus congruence lattice can exceed lift ratio $k/m_{\text{eff}} = 2$ — pinning unconditional single-modulus methods at $O(N^{1/5})$.
- **Bonus live group-law algorithms:** Pure $\mathbb{Z}/N\mathbb{Z}$ **CM-Curve Pollard–Strassen $O(N^{1/4})$** (zero $\sqrt{-1} \bmod N$) and **Purely $\ell$-adic Lucas ($p+1$) Dual Harvey $O(N^{1/5})$** (half the polynomial degree of $\mathbb{G}_m$).

### 5.4 Live Breakthrough: Multi-Prime Product-Tree $\ell$-adic $\tilde{O}(N^{1/6})$
To beat $O(N^{1/5})$, we killed Thue's $\sqrt{\ell}$ coefficient inflation ($d_{\text{coeff}} = 0$):
1. Sieve all primes $\ell \in [D, 2D]$ ($D \approx 0.85\,N^{1/6}$) and set $P_D = \prod_\ell \ell^2$.
2. Compute $\Gamma = a_0^{16 P_D} \bmod N$ and all leaves $g_\ell = a_0^{16 P_D / \ell^2} \bmod N$ once via a **divide-and-conquer exponent product tree** in $\tilde{O}(N^{1/6})$ time.
3. Build **one** polynomial $F(X) = \prod_{j=0}^{W-1} (X - \Gamma^j) \bmod N$ of degree $W = O(N^{1/6})$.
4. Sweep tiny odd coprime pairs $(a, b) = O(\sqrt{\log N})$: whenever $\ell^* \in [D, 2D]$ divides $ap - bq$, multiplying by $P_D/\ell^{*2}$ decouples $\ell^*$ from $j^*$, giving $\Gamma^{j^*} \equiv g_{\ell^*}^{a + bN - r_{\text{crt}}} \pmod p$.

- **Live benchmark (pure Python):** After fixing a 16-wheel leaf-exponent bug (`^16` only on $\Gamma$, not leaves $g_d$), factored dense balanced **48-bit** semiprimes in **10.4 ms** (**24.0× faster** than unconditional $N^{1/5}$), **56-bit** in **17 ms**, and **64-bit hard safe-prime semiprimes** ($2942052599 \times 3715147859$) in **107 ms** in pure Python (empirical slope `0.1561`–`0.1686`).
- **Smooth-Sieved Composites & Exact LCM Exponent Tree ([door-c-smooth-composites.py](scratch/door-c-smooth-composites.py)):** Using $L_D = \operatorname{lcm}_{d \in [D, 2D]} d^2$ (bit-length `4.66–4.85 D`, zero $\log D$ blowup) with precomputed prime-power Hensel roots + CRT ($1.00$ expected roots/composite), 300-semiprime audits confirm Ford's divisor distribution collapses average $(a,b)$ pairs at 64b from `10.17` (prime-only, median `8`) to `3.51` (all-odd composites, median `2`), giving an asymptotic $\Theta((\ln N)^{-0.704})$ win (with near parity at 32–64b).
- **2-Layer Decomposition & Bivariate Coppersmith Obstruction ($\Omega(N^{1/6})$ Conservation, [door-c-two-layer-audit.py](scratch/door-c-two-layer-audit.py)):** CRT lift coupling $t(d_1, d_2) = (r_2 - r_1)(d_1^{-2} \bmod d_2^2)$ produces a **100% full-rank** group matrix $M[d_1, d_2] = g^{t(d_1,d_2)} \bmod p$ (blocking bilinear decoupling), and bivariate Coppersmith on $ap^2 - (r_d + d^2 y)p + bN = 0$ hits a **1-Line Redundancy Theorem** ($p = p_0 + d x_1$ automatically satisfies $s \equiv r_d \pmod{d^2}$), locking Jochemsz–May + LLL at $\delta_{\min} \to 1/4^+$.

### 5.5 Geometric Escape Bounds (Hyperbola Incidence & 2D-Torus $k$-SUM)
Independent fine-grained complexity analysis (Ahorn `gpt-6.3-astra`) closes both geometric escape routes out of the $O(N^{1/3})$ / $O(M^{4/3})$ barrier:

- **2D Translated Hyperbola Incidence $(x+u)(y+v) = C$:**
  - General translates: exact **$O(M^{4/3})$** (removing $+\varepsilon$ via Chan–Zheng decision trees + hierarchical cuttings).
  - Exact 1D algebraic support ($uv = C$, fixed $uv = D$, or any bounded-degree curve $G(u,v)=0$): **$\Theta(M \log M)$** (tight by Ben-Or).
  - Union of $D$ distinct product levels $u_j v_j$: $O(\min\{M^{4/3},\; M\log M + MD\log(2+M/D)\})$ (beating $M^{6/5}$ requires $D \le M^{1/5}$).
  - Thin band $|uv - C| \le \Delta$ (even $\Delta = M^{-100}$): explicit point-line perturbation reproduces the exact sign pattern of $\Omega(M^{4/3})$ hard point-line incidences inside the band, giving an **$\Omega(M^{4/3})$** lower bound for all sign-uniform partitioning / exclusion-certificate algorithms.
- **2D-Torus $k$-SUM ($\sum_{i=1}^k p_i \bmod 1 \in [0,\epsilon)^2$):**
  - Critical density $\epsilon_{\text{crit}} = \Theta(M^{-k/2})$ (Poisson($\lambda$) by Chen–Stein).
  - **New deterministic time–space trade-off (Schroeppel–Shamir streaming):** Coarse-index + remainder split at $D = \lceil k/\epsilon \rceil$ yields **$T = O_k(M^{\lceil k/2 \rceil}\log M + Z)$** and working space **$S = O_k(M^{\lceil k/4 \rceil})$** for both decision and reporting.
  - **Lower bounds:** 1-line embedding $\phi(x) = (\frac{x}{R}\bmod 1,\; -\frac{x}{R}\bmod 1)$ forces $\Omega(M^{\lceil k/2 \rceil - o(1)})$ under the $k$-SUM conjecture for every $\epsilon \le 1/2$; at critical density $\epsilon = M^{-k/2}$, uniform random 2D-torus $k$-SUM is fine-grained equivalent to uniform random modular $k$-SUM in $\mathbb{Z}_{D(D-1)}$.

### 5.6 Higher-Dimensional Hensel–Taylor Conservation on Genus-$g$ Jacobians ([dir2-genus2-jacobian.py](scratch/dir2-genus2-jacobian.py))
- **The $7/3$ Twist:** On the CM $\mathbb{Z}[\zeta_5]$ genus-2 Jacobian ($y^2 = x^5 + a$), the norm equations $x_1 x_4 = x_2 x_3 = p$ reduce manifold dimension to $D = g+1 = 3 < 4 = d$. At $(w,k) = (4,7)$, all 4 coordinates lift simultaneously mod $\ell^7$ with an $\ell^{-3}$ consistency filter, beating the 1D raw lift ceiling with **$k_{\text{tot}}/m_{\text{eff}} = \frac{3g+1}{g+1} = \frac{7}{3} = 2.3333 > 2$** (verified live mod $11^7$, sharp failure mod $11^8$).
- **Higher-Dimensional Conservation Theorem:** Jet-space + coset-coverage counting bounds dimension-normalized efficiency by $\frac{1 + k_{\text{tot}}/m_{\text{eff}}}{d} \le \frac{1}{D} + \frac{2}{d} \le 3$, **uniquely maximized at $(D,d) = (1,1)$** ($\mathbb{G}_m$ and Lucas $T_2$). Combined with full-rank 4D smearing ($\det(M_{\pi_p}) = p^2$), CM factoring scales as $\alpha_{\text{CM}}(g) = \frac{2g(g+1)}{7g+3}$ ($2/5$ at $g=1$, $12/17$ at $g=2$, $1.0$ at $g=3$), locking every genus-$g$ abelian variety (generic, RM, CM, modular $X_0(\ell)$, supersingular) at $\alpha \ge 1/5$.

### 5.7 Deterministic Subexponential $L_N[1/2]$ Relation Harvesting up to 96 Bits ([dir4-product-tree-relations.py](scratch/dir4-product-tree-relations.py))
- **Practical deterministic crossover into $L_N[1/2]$ (zero randomness):**
  - **MITM Closest-Root Smooth-$a$ CRT + Bernstein Batch-Smoothness Tree (pure Python):** Enumerates squarefree $a = 8 q_1 \cdots q_s$ with a single Knuth–Schroeppel multiplier $k^* N \equiv 1 \pmod 8$ and extracts closest CRT roots via MITM, shrinking candidate $|c|$ **16–17 bits below MPQS** (`44.8b` vs `62.0b` at 96b) and cutting $\mathbb{F}_2$ matrix dimension $2.4\times\text{–}2.7\times$. Factors **64b in 11.3 ms** (**7.7×** vs Door C $N^{1/6}$), **72b in 21.2 ms** (**39.1×** vs Door C), and **96b in 343 ms** (slope `0.1211`, $L_N[1/2, 0.68]$).
  - **MPQS (`sqrt_mod_p2` Hensel lift from Door C) + C-SIMD NumPy Sieve:** Wins wall time by **3×–5×** (`3.5 ms` at 64b, `6.2 ms` at 72b, **`66 ms` at 96b**, slope `0.1101`, $L_N[1/2, 0.61]$) because $O(\log\log B)$ byte-sieve additions beat Bernstein's $O(b_z \log^2 B \log\log B)$ bigint tree ops on 1D intervals.
- **Four Barriers Blocking *Provable* Deterministic $L_N[1/2]$:** (1) short-interval smooth values of $Q(x)$ (even RH needs $H \ge X^{1/2}$), (2) black-box character-sum / Ramanujan expander hitting sets (Burgess $N^{1/4+\varepsilon}$, expander mixing $N^{1-o(1)}$), (3) Coppersmith-small $x^2 - kN$ radius decay ($2\prod 2/\sqrt{q_i} \to 0$), and (4) deterministic coset separation $x \not\equiv \pm y \pmod N$ (Burgess least quadratic nonresidue).

---

## 5B. Round 4 — All Four Open Doors Resolved

1. **Open Door 1 — 3D Cube-Telescoping Contraction ([open1-3d-cube-contraction.py](scratch/open1-3d-cube-contraction.py)):**
   - Pure mixed-bipartition PT ($\rho = 1/\sqrt{3}$) fails end-to-end ($\rho_{\mathrm{alg}} = (2 + 1/\sqrt{3})/3 = \mathbf{0.8591}$, confirmed by exact $2^{12}$ bitmask cutwidth DP on $K_{12}$).
   - **1-Level End-to-End Breakthrough:** Replacing Option B with an $L_Z/R_Z$-aligned internal 2-way crossing (**Option C + Option A**, $\mathbb{F}_{10^9+7}$-verified on $T_{\mathrm{cube}}(2), T_{\mathrm{cube}}(3)$, $O(\lambda)$ pieces/box) strictly breaks $1/\sqrt{2}$ in a single plane-merging level: **$\rho_{3\mathrm{D}}^* = \mathbf{0.674001} < 0.707107$** (first FMM-free 2-level factoring exponent $< 0.50n$: $2^{0.4766n}$ / $2^{0.4543n}$).
   - **Why 3D still cannot beat 2D VOA:** Asymptotic #SAT exponent $\alpha_d = \frac{\log_2(1/\rho_d)}{\log_2 d}$ gives $\alpha_3 = 0.5000 = \alpha_2$ even at the ideal Euclidean floor $1/\sqrt{3}$ ($\alpha_3 = 0.3591$ for $\rho_{3\mathrm{D}}^*$), and 2-level `3D+2D` crosses at $2^{79.88}$ bits (VE) vs 3-level 2D VOA's $2^{47.36}$ bits (VE) / $2^{36.00}$ bits (rect-FMM).
2. **Open Door 2 — Unconditional Almost-All Deterministic $\tilde{O}(N^{1/6})$ Theorem ([open2-unconditional-one-sixth.py](scratch/open2-unconditional-one-sixth.py)):**
   - **Proved unconditionally (zero GRH, zero Ford–Mertens, zero Siegel-zero issue):** Using $Z_\ell \in \{0,1\}$ (for $2H^2 < D$) and Montgomery–Vaughan's Multiplicative Large Sieve on primitive conductors $q^* \in [D, 4D^2]$ gives deterministic **$\tilde{O}(N^{1/6})$** on $1 - O((\ln N)^{1-2c})$ of all balanced semiprimes ($H = (\ln N)^c$, $c > 1/2$) and **$O(N^{1/6+5\varepsilon/3}) < O(N^{1/5})$** on a **power-saving $1 - O(N^{-2\varepsilon}\ln N)$** fraction ($0 < \varepsilon < 1/50$).
   - **Exact worst-case obstructions:** 4-line closed-form local CRT adversary blocks *all* $d \in [D, 2D]$ up to $H = (\frac{1}{2}-o(1))\sqrt{D}$; unconditional worst-case $< O(N^{1/5})$ reduces to proving $|K(q; D)| < D^{9/8}$ on the bilinear Kloosterman sum at $D = p^{1/3}$ (below Cauchy–Schwarz $D^{3/2}$). Drop-in **Min-Window-Width (`b > 0` first)** schedule cuts prime-only work **1.68× avg / 3.14× worst-case**.
3. **Open Door 3 — Compiled Native C++20 + Montgomery + NTT Engines ([open3-native-engine/BENCHMARK_REPORT.md](scratch/open3-native-engine/BENCHMARK_REPORT.md)):**
   - **905/905 verified exact factorizations** (zero randomness, single-threaded Apple M1 Ultra, 40–128 bits):
     - **Native Door C $\tilde{O}(N^{1/6})$ (`Mont128` + 62-bit 3/4/5-prime NTT + BLS multipoint eval):** **64b** safe prime in **11.15 ms** (`prime`) / **12.32 ms** (`sqfree`), **80b** in **104.4 ms** (`sqfree`), **96b** in **682.7 ms** (`sqfree`, `443 ms` best on `all_odd`, wall-clock slope `0.1783`). **Exact prime-vs-composite crossover mapped at 76–80 bits**, where `sqfree` pulls ahead **2.5×–3.7×**.
     - **Native Deterministic $L_N[1/2]$ (C++20 + GMP 6.3.0):** **96b** safe prime in **1.83 ms** (`SIQS`) / **1.93 ms** (`MPQS`) / **23.1 ms** (`MITM-CRT+Bernstein`); **128-bit hard safe-prime semiprimes** in **15.63 ms** (`SIQS`, slope `0.0935`), **19.27 ms** (`MPQS`), and **273.1 ms** (`MITM-CRT+Bernstein`, candidates **22.1 bits smaller**, 1LP+2LP beats 1LP by **1.22×–1.31×** below 96b).
4. **Open Door 4 — Deterministic Class-Group $\operatorname{Cl}(-kN)$ & Large-Sieve Derandomization ([open4-classgroup-derand.py](scratch/open4-classgroup-derand.py)):**
   - **`Cl(-kN)-MITM + Bernstein` (imaginary-quadratic twin $b^2 + kN = 4ac$):** Factors **96-bit** balanced semiprimes in **124.3 ms** in pure Python (2.7× faster than `QS-MITM`, within **1.94×** of NumPy `MPQS`, lowest scaling slope **`0.0929`**, $L_N[1/2, 0.5224]$), with **300/300 PASS (0 exceptions)** across 48b & 64b batches and **5.87×** Siegel-zero inert-starvation escape.
   - **Exact theoretical map:** Even under GRH, worst-case deterministic class-group factoring is still $O(N^{1/5+\varepsilon})$ (deterministic hitting of $\mathcal{S}_B \subset \operatorname{Cl}(\Delta)$ is the single remaining GRH gap); unconditionally, Heath-Brown's Quadratic Large Sieve + smooth-number Bombieri–Vinogradov prove zero-free strip $\operatorname{Re}(s) > 3/4$, genus separation below $(\ln N)^9$, and $\ge K + \ln X$ smooth QS relations for $1 - o(1)$ of balanced semiprimes $\mathcal{S}_2(X)$.
5. **Round 5 (Frontier 1) — Self-Randomizing / Variable-Curve $\tilde{O}(N^{1/6})$ & Conservation Law ([frontier1-self-randomizing.py](scratch/frontier1-self-randomizing.py)):**
   - **Laurent-Degree Rigidity ($\mathbb{G}_m/T_2$):** Beating $O(N^{1/5})$ via a degree-$d$ Laurent lift uniquely requires $(d, k) = (1, 2)$, where $S'(X) = a - bN/X^2$ is identically independent of any constant shift $c_0$ — rigidly locking $\ell^2$-lifting to $ap - bq$.
   - **Self-Randomization vs. Decoupling Conservation Law:** Variable-order groups ($E_t$, $\operatorname{Cl}(-4kN)$) destroy $p \cdot q = N$ ($\Theta(N^{3/4})$ Hasse cross-term), and averaging the Large Sieve over the algorithm's own parameter space $\mathcal{T}$ requires $|\mathcal{T}| \gg D^2 = N^{1/3}$ vs the $< N^{1/5}$ budget $|\mathcal{T}| < N^{1/30}$ (**$N^{3/10}$ gap**; Deligne/Weil stalls at $T > p^{1/2} = N^{1/4}$).
   - **Two New Live Self-Randomizing $\tilde{O}(N^{1/6})$ Algorithms (Stage-1 $P_D$ at $D = N^{1/6}$ + Stage-2 BSGS, $\sim 50\%$ hit rate/prime, $O(1)$ sweeps):**
     - **Alg A ($E_t$ + PS-BSGS):** Unconditional Las Vegas $\tilde{O}(N^{1/6})$ (`avg 1.20` curves), unbalanced $\tilde{O}(p^{1/3})$ (56b unbalanced in `18.5 ms`), slope `0.1638`.
     - **Alg B ($\operatorname{Cl}(-4kN)$ + Pure Hash-Table BSGS, zero GRH, zero poly ops):** Beats Shanks's GRH $O(N^{1/5})$ to $\tilde{O}(N^{1/6})$ without GRH; factors **64-bit safe-prime semiprimes in `32.4 ms`** in pure Python (`avg 1.55` multipliers, slope `0.1677`).

---

## 5C. Frontiers 2–3 & Five Cross-Field Tracks (Tracks 1–5)

1. **Frontier 2 — Harvey $O(N^{1/5})$ + Higher-Dimensional Coppersmith Lattices ([frontier2-harvey-coppersmith.py](scratch/frontier2-harvey-coppersmith.py)):**
   - **Universal Adelic Laurent–Lattice Conservation Law:** $\alpha(e, r, \gamma) = \frac{e}{2(r+1-\gamma)} \ge \frac{e}{2(2e+1-\gamma)}$ locks all $e \ge 2$ forms at $\ge 1/5$; higher-$(m,t)$ Coppersmith + shared BSGS obeys $\alpha(m, d) \ge \frac{d+1}{4(d+2)} \ge 1/5$ with strict unique minimum at $(m,t) = (1,2)$ (`3×3` LLL).
   - **New 3×3-LLL Re-Derivation of Harvey $O(N^{1/5})$:** Exact 3×3 Coppersmith LLL on $B = O(N^{1/5})$ boxes automatically extracts Harvey's optimal Dirichlet pair in $\lambda_2$ (live empirical slope `0.2008`, zero divisor-hit assumptions).
2. **Frontier 3 — Native C++20 Multi-Limb `Mont256` / `SIQS` to 252 Bits & Native Alg B ([open3-native-engine/BENCHMARK_REPORT_V2.md](scratch/open3-native-engine/BENCHMARK_REPORT_V2.md)):**
   - **273/273 verified zero-randomness factorizations** (Apple M1 Ultra): multi-limb `SIQS` factors **192b in `470 ms`**, **224b in `4.30 s`**, **240b in `15.59 s`**, and a **252-bit (76-digit) hard safe-prime semiprime in `37.68 s`** (12T; exact 1LP $\to$ 1LP+2LP crossover at **~201.3 bits** 1T and **< 192 bits** 12T).
   - **Native Alg B (`engine3_cl_bsgs.cpp`, 128-bit `NUCOMP` at 4.85M ops/s):** Beats native NTT Door C `sqfree` by **3.9×–8.6×** (**64b in `2.68 ms`**, **96b in `97.2 ms`**, **112b in `815 ms`**).
   - **Native `Cl(-kN)-MITM` vs `QS-MITM`:** Equalized in C++20, both converge to $L_N[1/2, 0.727]$ while `QS-MITM` keeps a `1.09×–1.53×` lead (`215 ms` vs `315 ms` at 128b).
3. **Track 1 — Deterministic End-to-End Degree-3 GNFS ($L_N[1/3]$) + Bernstein Dual Cofactorization ([track1-gnfs-product-tree.py](scratch/track1-gnfs-product-tree.py)):**
   - **12/12 verified zero-randomness GNFS factorizations** (32–72b, **64b in `0.468 s`**, **72b in `1.673 s`**) with Kleinjung cubic selection, Bernstein dual trees, and deterministic $q$-adic Newton–Hensel algebraic square root.
   - Bernstein beats trial division on GNFS dual survivors at $B \approx 2{,}000\text{–}4{,}000$ in C++20/GMP (`8.2×` at 128b, `337×` at 256b); GNFS overtakes native C++20 `SIQS` at **~315–350 bits (95–105 digits)** with CADO-style 4LP filtering (`390 bits` conservatively).
4. **Track 2 — Regev's Multi-Dimensional Exponent Lattice & Schnorr CVP/BKZ Thresholds ([track2-regev-exponent-lattice.py](scratch/track2-regev-exponent-lattice.py)):**
   - **Regev $\mathcal{L}_{\text{Regev}}^*$ Poisson–Sinc Spectrum Theorem:** Centered dual-lattice SVD hits **100% full rank** ($\chi_{\text{dual}} = Q^{d/2}$, zero prime-ordering sensitivity, matching generic random lattices of the same determinant) and volume-law entanglement $\chi_{\text{dual}} \ge \Omega(\sqrt{|G|}) = \Omega(2^{n/2})$ at Regev's sampling scale.
   - **Schnorr CVP / BKZ No-Go Theorems:** Matching `SIQS` requires Granville $a \ge 2 \implies d, \beta = \Omega(n^2/\ln n)$ (super-exponential BDGL16 sieving $\exp(\Omega(n^2/\ln n))$); **all** amortized BKZ + Bernstein hybrids are unconditionally locked at **$L_N[1/2, \sqrt{2} - o(1)]$** (`165.1b` at RSA-2048 vs `124.7b` `SIQS` / `116.9b` `GNFS`), losing empirically by **415×–10,000×+** across 32–96b.
5. **Track 3 — Modular Forms $S_2(\Gamma_0(N))$ & Supersingular Isogeny Graphs ([track3-modular-forms-isogenies.py](scratch/track3-modular-forms-isogenies.py)):**
   - Verified **196/196** Eichler–Selberg $\operatorname{Tr}(T_m)$ and **196/196** Yamauchi $\operatorname{Tr}(T_m W_N)$ matches against Manin M-symbols: $\operatorname{Tr}(T_1) \iff$ factoring, $\operatorname{Tr}(T_m) \iff$ QRP, $\dim = \Theta(N)$, and $W_N$ blows the discriminant to $4mN$ ($\operatorname{Cl}(-4mN)$).
   - Live blind $\Phi_3$-resultant supersingular walk factors **15/15** semiprimes up to 30b (`132.5 ms`), but 23/23 Brandt–Ramanujan + quaternion-norm checks lock it at $\deg P_d \ge \Omega(p^{1/2}) = \Omega(N^{1/4})$.
6. **Track 4 — Holonomic / $D$-Finite Compression of $B! \bmod N$ & $\tau$-Conjecture ([track4-holonomic-factorial.py](scratch/track4-holonomic-factorial.py) + Astra Cross-Check):**
   - Exact $\Omega(\sqrt{B})$ conservation theorems for $k$-way shift grids, full-rank factorial Hankel $\prod(k!)^2$, rational separation rank $1 + \min(s, p-s)$ (Astra), and characteristic-0 Gevrey $rM = \Omega(B)$. Explicit zero-division $\{+, -, \times\}$ SLP achieves exact **$2\sqrt{B} - 2$** non-scalar multiplications (matching Astra's $\lceil 2\sqrt{B} \rceil - 2$ explicit-block lower bound and proving $c = 2$ in Shub–Smale's $\tau$-conjecture is sharp).
   - **Astra Kloosterman classification ($D = p^{1/3}$):** Generic bounded weights are unconditionally locked at $D^{3/2+o(1)}$, whereas unweighted/bounded-variation weights already beat $D^{9/8}$ ($D^{1+o(1)}$), proving worst-case $|K(q; D)| < D^{9/8}$ must exploit the multiplicative convolution structure $c_H = \mathbf{1}_{[1, D/H]} * \mathbf{1}_{[1, H]}$.
7. **Track 5 — Carry-Free Pseudo-Mersenne Ising / Tropical Tensor Networks & BP ([track5-carryfree-ising-tropical.py](scratch/track5-carryfree-ising-tropical.py)):**
   - Eliminating carries via pseudo-Mersenne CRT makes the spin glass *sharper* (Derrida REM golf course, $\Delta E_1/\langle E \rangle \to 1.0$, FDC $\to 0$, exact zero-Jacobian BP 1-RSB paramagnetic trap); tropical $(\min, +)$ obeys the exact same $S_{\text{trop}} \ge 2.00n$ barrier (Shift-to-Biclique + Turán) while killing crossing compression ($\rho_{\text{trop}} = 1.0000$).

---

## 5D. Option A — Attacking Worst-Case $< O(N^{1/5})$ via ATG & Structured Trilinear Kloosterman Sums

1. **Angle 1 — Arithmetic Tensor Geometry (ATG: SNF / Adelic Product Formula / Two-Error / $abc$) Obstructed ([optA-atg-avoidance.py](scratch/optA-atg-avoidance.py)):**
   - Raw $M_{p,q}(H)$, Hadamard $M^{\odot(H-1)}$, and residue $R^{(\ell)}$ lifts have $\ell$-adic SNF blind to $[D, 2D]$ hits; cleared Cauchy $\widetilde{C}$ sees hits locally but fails globally because ATG inequalities upper-bound rank drop (making avoidance = zero drop strictly easier) and $|\det(\widetilde{C})|$ is scale-invariant outside $[D, 2D]$.
   - Single-equation $abc$ ($q \le 0.52 \ll 1$) and eliminated-triple $abc$ ($q \approx 1/3$ on squarefree rough semiprimes $r_1 r_2$ and 4-prime $D$-smooth products $r_1 r_2 r_3 r_4$ with zero divisors in $[D, 2D]$) are completely vacuous; real ALL-divisor-avoiding prime pair $(4129, 4421)$ has *smaller* $abc$ quality (`0.387`) than typical hitting pairs (`0.451`). The band $[D, 2D]$ carries only $\frac{\ln 2}{3\ln D} \to 0\%$ of height (`99.9991%` CRT entropy survives).
2. **Angle 2 — Structured Trilinear Kloosterman Sum $K_H(q; D)$ at $D = p^{1/3}$ ([optA-kloosterman-conv.py](scratch/optA-kloosterman-conv.py) + Ahorn `gpt-6.3-astra` persistent):**
   - **Sharpened uniform bounds (Ahorn via Shiu's theorem):** $|K_H(q; D)| \ll_\beta H D \log^2 D$ (hard cutoff), $O_{\beta,w}(H D \log D)$ (smooth $w(h/L)$), exact $\operatorname{RMS}_{q \neq 0} \asymp_\beta D(\log D)^2$ (via $3 \times 3$ matrix factorization of $b_1 h_1 d_2 = b_2 h_2 d_1$).
   - **Balanced-prime counterexample refuting two-sided polylog bounds (Door C):** $q = p + M_0 \in (p, 2p)$ with highly composite $M_0 \le p/10$ gives $\operatorname{Re} K(p+M_0; D) \ge D\exp(c\ln p/\ln\ln p) \gg H D$ for all $H = (\ln p)^A$ (verified live on 19b/22b primes at `3.56× HD`), forcing either polynomial $H = D^\beta$ or one-sided bounds.
   - **Exact obstructions locking all standard analytic methods above $\beta = 1/8$ (Door C + Ahorn):**
     - Summing over $h$ first + $|\cdot|$ fails unconditionally (Fejér tautology $\ge HD$; Dirichlet Lebesgue constant $\frac{4}{\pi^2} H D \ln(D/H)$).
     - Summing over $(b, h)$ perfectly + $|\cdot|$ over $d$ fails unconditionally ($\max_q \sum_d |F_{H,L}(q\bar{d}/p)| \gg HD$ via rational major arcs) — **signed cancellation across $d$ is indispensable**.
     - Arbitrary $h$-weights fail for all $\beta \le 1/5$ ($\ge D^{21/16}$ at $\beta = 1/8$); completed $\{b\bar{d}\}$ moments fail for $\beta \le 1/3$; reversed $\{h\bar{d}\}$ moments require the **48th centered moment** ($r = 24$) at $\beta = 1/8$.
   - **Exact remaining problem (Ahorn Poisson-dual form):** Uniform asymptotic $\sum_{b \le H} \sum_k \sum_{d \in [D,2D],\, d \mid qb+pk} \operatorname{sinc}^2\!\big(\frac{(L+1)(qb+pk)}{pd}\big) = \frac{H|I|}{L+1} + O(H^2 D^{-\delta})$ at $H = D^{1/8}$ (or Bruggeman–Kuznetsov spectral cancellation on the off-diagonal of Cauchy–Schwarz in $b$).
3. **Path 3A — Exact Hecke-Character Fourier Spectrum of $\mathcal{S}_B \subset \operatorname{Cl}(-kN)$ ([path3a-classgroup-fourier.py](scratch/path3a-classgroup-fourier.py)):**
   - **Closed for generic small-bias / $L^1$ derandomization:** Exact multi-D DFTs up to 32 bits ($h = 23{,}384$) show $\mathcal{S}_B$ is asymptotically **Fourier-flat** ($L_1(\mathcal{S}_B)/\delta = \Omega(N^{1/4})$, empirical slope `+0.53..+0.62`), with zero concentration on genus (`0.00–0.27%`) or low-order (`0.00–0.78%`) characters. At the Hildebrand–Tenenbaum saddle point $\alpha \to 1^-$, the Hecke Euler-product log-variance converges to $V(\alpha, B) \to \sum_{p\text{ splits}} 2/p^2 = O(1)$, capping the finite-$N$ suppression at an $O(1)$ constant (`0.618` when $p=2$ splits vs `0.739` when inert).
   - **Signed-alignment silver lining:** Because both $\widehat{\mathbf{1}_{\mathcal{S}_B}}(\psi)$ (`5/5` top peaks $> 0$) and short Bach-generator Cayley walks $\widehat{\mu_t}(\psi)$ peak positively on the *same* small-prime-aligned characters while $\widehat{\mu_t}$ damps the 99% flat bulk, $\mu_t(\mathcal{S}_B)$ stays **strictly above $\delta$** at every step $t$ (beating Expander Mixing by **35×–85×** on 30-bit $h = 7{,}276$).
4. **Door 1 — Positive-Definite Minorants & Lovász-$\vartheta$ / Delsarte Obstruction in $\operatorname{Cl}(-kN)$ ([door1-posdef-hitting.py](scratch/door1-posdef-hitting.py) + Ahorn `gpt-6.3-astra` persistent):**
   - **Unconditionally closed at $\Omega(N^{1/4})$ support size:** Any non-negative measure $\mu$ with $\widehat{\mu} \ge 0$ supported on $L_N[1/2]$ elements obeys $\mu(1) \ge 1/|\operatorname{supp}(\mu)|$ (trapping all $L_N[1/2]$ walks at the trivial identity class $g = 1$).
   - **Exact Delsarte / Lovász-$\vartheta$ hierarchy (Ahorn + verified live):** On $\Gamma = \operatorname{Cay}(G, \mathcal{S}_B \setminus \{e\})$, $\frac{N}{h} \le \frac{\omega(\Gamma)}{h} \le \frac{1}{\vartheta(\Gamma)} \le R_{\le}(\mathcal{S}_B) \le \frac{1}{\alpha(\Gamma)} \le \delta$, and the Master Sandwich gives $\Phi_{\mathrm{PD}}(\mathcal{S}_B) \le \frac{\lambda_{\max}}{1 - \delta + \lambda_{\max}} = O(N^{-1/4 + o(1)})$ under ERH. Quotienting by $G^2$, shifting to cosets, and signed reweighting preserving $\operatorname{Re}\widehat{\eta} \ge 0$ all fail identically.
5. **Door 2 — Bruggeman–Kuznetsov / Deshouillers–Iwaniec Spectral Cancellation on $\mathcal{O}(q)$ ([door2-kuznetsov-spectral.py](scratch/door2-kuznetsov-spectral.py) + Ahorn `gpt-6.3-astra` persistent):**
   - **Closed across the entire target range $0 < \beta \le 1/2$ (even under full Ramanujan $\theta = 0$ and $\operatorname{GL}_2$ Lindelöf):**
     - **Exact Poisson–Reciprocity & 3 Kloosterman Formulations (Ahorn):** Cauchy–Schwarz in $b$ (with $b = 0$ excluded, else $\phi(0)|A_0|^2 \asymp D^{4-2\beta}$) yields diagonal $\Delta(q) \ll D^{2+o(1)}$ and off-diagonal $m = 0$ term $O(D^2 \log L)$ (acceptable for $\delta < \beta/2$). However, Poisson in $b$ yields a **single prescribed residue class** $Cn \equiv qm \pmod p$ (reduced dual length $R_{\mathrm{dual}} = C/H = D^{2-\beta}$), not independent length-$p/H$ coefficients; obtaining a genuine Kloosterman sum requires an extra additive completion in Level 1 ($c = d_1 d_2$), Level $p$ ($\Gamma_0(p)$ mixed cusps $(\infty, 0)$ with geometric Bessel modulus $d\sqrt{p} \asymp D^{5/2}$), or completed $(d_1, d_2) \bmod p$ — each introducing coupled oscillatory phases and factor-dependent modular restrictions on $A_c(m)$.
     - **Sharp spectral thresholds (Door C + Ahorn):** Standard Deshouillers–Iwaniec, Bettin–Chandee, and KMS fail to give *any* power saving on $0 < \beta \le 1/2$ even under full Ramanujan ($\theta = 0$): $\Gamma_0(p)$ DI locks at **$\beta_{\mathrm{Kuz}} = 2/3$** (`39/41` with Kim–Sarnak $\theta = 7/64$), Level-1 DI at `4/5`, and BC/KMS at `> 1` (vs target $\beta < 1/8$).
     - **Unconditional $\ell^2$ Large-Sieve Obstruction (Ahorn):** Any argument replacing the structured convolution coefficients from $m = bh$ by arbitrary coefficients of the same $\ell^2$ norm — even preserving exact multiplicative support — loses too much to reach the target across the entire range.
6. **Unconditional Almost-All Deterministic $L_N[1/2]$ Attack — Theorems 1C, 2 & 3 ([almost-all-l12-parity.py](scratch/almost-all-l12-parity.py) + Astra friable-number cross-check):**
   - **Part 1 — PROVED UNCONDITIONALLY (Theorem 1C):** Naive fixed-$x$ Dixon / QS variance is obstructed by an irreducible $\Theta(\frac{\ln\ln X}{\ln X})$ raw QR variance floor (Theorem 1A) and binary shifted-smooth correlations (Theorem 1B; Astra independently confirmed $C_h(X, B) \le X \delta_B^{13/8+o(1)}$ vs $X \delta_B^2$ and relative asymptotic only for $\ln(X/H) \le (\ln X)^{3/4-\varepsilon}$). **Bypass:** An explicit 4-fold $\delta$-biased primorial sumset $\mathcal{X} = x_0 + \mathcal{U}_1 + \mathcal{U}_2 + \mathcal{U}_3 + \mathcal{U}_4$ (via $\mathbb{Z}/L\mathbb{Z} \cong \prod_{i=1}^r \mathbb{Z}/p_i\mathbb{Z}$ + MGG derandomized squaring + expander walks) reduces $S_{\mathcal{X}}(N)$ via Parseval to the full-interval smooth count $S_{\mathrm{unif}}(N)$, whose major arcs $q \le K_1 = L_X[1/2, \frac{1}{2}+o(1)]$ are killed unconditionally by **Harper (2012, Thm. 1)**. This **unconditionally harvests $\ge \pi(B)(\ln X)^2$ distinct $B$-smooth relations ($B = L_X[1/2, 1]$) for $1 - O((\ln X)^{-(A-2)})$ of all balanced semiprimes $N = pq \in [X, 2X]$** (zero randomness, zero GRH/ERH/Mertens).
   - **Part 2 — Joint Mod-$p$/Mod-$q$ Parity Wall ELIMINATED (Theorems 2 & 3):**
     - Standard $\mathbb{F}_2$ splitting (Dixon, QS, $\operatorname{Cl}(-N)[2]$) hits the exact coupled mod-$p$/mod-$q$ parity wall ($\delta_{p,q} \in \operatorname{colspan}_{\mathbb{F}_2}(E)$ / $L_{\mathrm{split}} \not\subseteq V_{\mathrm{rel}}$; verified on 200 consecutive semiprimes).
     - **Theorem 2 (Factor-Blind $\mathbb{Q}$-Rank Reduction — PROVED UNCONDITIONALLY):** Passing to $\operatorname{Cl}(-kN)$ ($k, \ell_0 \le (\ln X)^3$ with Rédei 4-rank $= 0$ via Heath-Brown's unconditional QLS), solving the **rational** system $R_{\mathrm{signed}}^T w = D e_{\ell_0}$ over $\mathbb{Z}$ (Hadamard $\log_2 D = L_X[1/2]$), stripping $2^{v_2(D)}$, and computing $[\mathfrak{p}_{\ell_0}]^{D_{\mathrm{odd}}}$ **deterministically splits $N = pq$ even if 100% of $\mathbb{F}_2$ kernel vectors fail** (verified live: **200/200** across all 6 residue/Legendre classes AND **200/200** on the adversarial parity-killed sublattice $2\Lambda_{\mathrm{rel}}$).
     - **Theorem 3 (Unconditional Signed Gram Off-Diagonal Annihilation — PROVED):** Exact parity cancellation $\tau_\ell(-x) = -\tau_\ell(x)$ kills **every** major arc identically ($\sum_{x \bmod \operatorname{lcm}(q,\ell\ell')} \tau_\ell(x)\tau_{\ell'}(x) e(rx^2/q) \equiv 0$, verified to `9.93e-16`), proving unconditionally (zero GRH, zero zero-density!) that $\mathbb{E}_{N \in I_N}[\|H_{\mathrm{off}}(N)\|_F^2] \ll (\ln X)^{-A} \implies \|H_{\mathrm{off}}(N)\|_{\mathrm{op}} < \frac{1}{10}$ for $1 - O((\ln X)^{-A})$ of all $N \in I_N$.
   - **Route 1 — $\mathbf{H}_{\mathrm{diag}}$ CLOSED 100% UNCONDITIONALLY ([almost-all-l12-hdiag.py](scratch/almost-all-l12-hdiag.py) + Astra linear-algebra cross-check):**
     - **Complete Unconditional Almost-All Deterministic $L_N[1/2]$ Factoring Theorem:** An explicit deterministic algorithm running in time $L_N[1/2, C]$ unconditionally splits at least a **$1 - O_A((\ln X)^{-A})$** fraction of all odd balanced semiprimes $N = pq \in [X, 2X]$ (zero randomness, zero GRH/ERH, effective via Harper 2012 Thm 1 + Harper 2016 `arXiv:1408.1662` $L^3$ restriction + elementary $2r$-th moments for $k \le (\ln X)^2$ and $\ell_0 \le \exp((\ln X)^{1/3})$).
     - **Key Closure Mechanism:** Using a 2-fold $\delta$-biased primorial sumset $\mathcal{X} = \mathcal{V}_1 + \mathcal{V}_2$ and a Three-Zone Circle Method (Zone 1: Harper 2012/2016 major arcs $d \le k Q_{\mathrm{sm}}$; Zone 2: Hölder $(3/2, 3)$ + Harper 2016 $L^3$ restriction; Zone 3: bilinear Weyl + Parseval), summing normalized variance of the centered unsigned co-occurrence matrix $\Delta_{C,\mathrm{off}}$ over all $M^2$ pairs collapses from $M^2$ to $u^2 = O(\ln X/\ln\ln X)$, yielding $\|\Delta_{C,\mathrm{off}}\|_{\mathrm{op}} \le (\ln X)^{-5A}$ and $W(S_0) \le (\ln X)^{-5A}$. Exact CRT involution $x \mapsto -1 - x$ on $y_x = x^2 + x + \frac{1+kN}{4}$ (including $p=2$) annihilates all major arcs of $H_{\mathrm{off}}$ and every $P^{(q)}_{\mathrm{off}}$ (`max |sum| = 4.44e-15`), giving $\|H_{\mathrm{off}}\|_F + \sum_{q \in S} \|P^{(q)}_{\mathrm{off}}\|_F \le 2(\ln X)^{-5A}$. Monotone iterative peeling contracts geometrically ($W(B_{r+1}) \le \frac{1}{10} W(T_r) \implies W(S_{\mathrm{final}}) \le \frac{10}{9} W(S_0) < W(\mathcal{L}_{\mathrm{valid}})$), and exact PSD Loewner dominance $P(S_{\mathrm{final}}) \preceq \sum_{q \in S_{\mathrm{final}}} P^{(q)}$ gives $H^{\mathrm{pruned}}_{G_{\mathrm{final}}, G_{\mathrm{final}}} \succeq \frac{1}{6 C_0 \ln\ln X} I \succ 0 \implies e_{\ell_0} \in \operatorname{rowspan}_{\mathbb{Q}}(R_{\mathrm{distinct}})$.
     - **Routes 2, 3, 4 Audited & Ruled Out:** Direct union bound fails ($B^{-c} \gg B^{-1}$, Hausdorff–Young + Harper $L^p$ window empty for $r \ge 2$); $B_1$-truncation collapses to Route 1; Gram-only solvability fails on explicit integer counterexample $R_K$ (confirmed independently by Astra's Sec 1.1, 3.1, 6.1 counterexamples).
     - **Verified Live:** 240/240 PSD Loewner checks, 48/48 sub-critical peeling injections ($r^*=1$, $W(S_{\mathrm{final}})/W(S_0)=1.0000$), and **12/12** live deterministic factorizations from $R_{\mathrm{pruned}}$ alone (`2.67 s`, exit 0).
   - **Independent Referee Audit, Lean 4.37.1 Formalization & LaTeX Preprint:**
     - **Adversarial Referee Audit ([referee-audit-l12.py](scratch/referee-audit-l12.py)):** Verdict **PASS WITH MINOR PATCHES** (0 fatal flaws; verbatim arXiv TeX verification of Harper `1208.5992` §3.3 & `1408.1662` Appendix confirming 100% effectiveness at $B = L_X[1/2, 1]$; 3,383 Zone-2 even-modulus checks; 612 Rédei 4-rank checks).
     - **Lean 4.37.1 Formalization ([`lean/`](lean/)):** 4,115 lines across 7 modules (`FinSum`, `Theorem2OddPartPowering`, `Theorem3CRTAnnihilation`, `Route1PeelingLoewner`, `DerandomizedSquaring`, `TopLevelComposition`, `AxiomsCheck`); `lake clean && lake build` passes (19 jobs, 0 errors, 0 warnings, 0 `sorry`s, 0 custom `axiom`s; all 38 headline theorems depend strictly on `[propext, Classical.choice, Quot.sound]`, with explicit $4 \times 3$ non-vacuity witness).
     - **LaTeX Preprint ([`paper/almost_all_deterministic_l12_factoring.tex`](paper/almost_all_deterministic_l12_factoring.tex)):** 1,486-line self-contained `amsart` manuscript (0 static errors/warnings, 23 references, 4 tables, incorporating referee patches and completed Lean 4 details).
7. **Paper #2 & Paper #3 Probes — Extending Beyond Paper #1:**
   - **Paper #2 — $\operatorname{Cl}(-D)$ Structure & $\mathbb{F}_p^*$ DLP in $L[1/2]$ ([paper2-cl-dlp.py](scratch/paper2-cl-dlp.py)):** Proves unconditionally (zero GRH) deterministic poly-time $\tilde{h}(-D) = h(-D)(1 + O((\ln X)^{-1}))$ (all but $O(X^{4/5})$ fundamental discriminants, verified `180/180`), unconditional generating set $G_{\mathrm{final}}$ of $\operatorname{Cl}(-D)$ (Kowalski–Michel $\operatorname{GL}_2$ + Heath-Brown QLS), unconditional finite-index lattice multiple $H_{\mathrm{rel}} = I \cdot h(-D)$ + deterministic self-certificate ($H_{\mathrm{rel}} < \sqrt{2}\,\tilde{h}(-D) \implies$ exact $h(-D)$ and $\operatorname{Cl}(-D)$), and unconditional deterministic almost-all-$h$ individual-log smoothing in $\mathbb{F}_p^*$ for *every* prime $p$ (`10006/10006` on $p=10007$). **Exact wall:** Proving exact index $I = 1$ ($\operatorname{rank}_{\mathbb{F}_q}(R \bmod q)$) without PSD order or $q^M \gg X$ hyperplane union bounds blocks both exact $\operatorname{Cl}(-D)$ index-1 and $\mathbb{F}_p^*$ DLP mod large $Q \mid (p-1)$.
   - **Paper #3 — Almost-All Deterministic $L_N[1/3]$ (GNFS) Smooth Norm Harvesting ([paper3-gnfs-l13.py](scratch/paper3-gnfs-l13.py)):** Base-$m$ linearization decouples rational ($bm - a$) and algebraic ($F_N(a, b)$) sides; 2D Diophantine Locking + Parseval kills all far minor arcs unconditionally (saving $L_X[2/3, -1/(2c_d)]$); Gallagher's Large Sieve closes irreducibility of $f_N(T)$ unconditionally; local singular-series centering removes the $\Theta((1-\alpha)^2)$ raw variance floor (`4.49×` live drop). **Exact walls:** (a) uniform rational pre-filtering $|\mathcal{P}_{\mathrm{rat}}(m)|$ needs short-interval relative smooth variance at $h = L_m[1/2]$ (non-uniform $m^*(X)$ exists unconditionally!), (b) intermediate divisors $q^* \mid \Delta = a_1 b_2 - a_2 b_1$ need projective collision rate $W(q^*) \ll 1/q^*$ (empirically `1.214/(q^*+1)`, closed under GRH), and (c) end-to-end $L_N[1/3]$ factoring hits an intrinsic $\mathbb{F}_2$ parity wall ($p, q$ unramified in $K = \mathbb{Q}(\alpha)$, quadratic twist blows norms to $b^{2d} N$, odd-part powering is trivial on $K^\times / K^{\times 2}$).

---

## 6. Side Tracks Audited & Ruled Out

- **Formal-group / ruler-wave / $n \& -n$ generalizations:** Local characteristic ($p^{h_p}$) cannot expose global group order without expanding to degree $\ge p_{\min}$ (and $R[[T]]/(T^r - 1) = 0$ blocks folding infinite formal series).
- **Radix-polynomial carry correction & harmonic/binomial $\binom{N-1}{b} \bmod N$:** Carry correction $\lambda_d = N/d - Q_N(B-d)$ is circular, batch GCD splitting is Pollard–Strassen $O(N^{1/4})$, $\binom{N-1}{b} \bmod N$ is Lucas's theorem (equivalent to $b! \bmod N$ / Shub–Smale $\tau$-conjecture), and 2-adic log compression does not transfer to unknown odd primes.

---

## 7. Complete Index of Verification Scripts

All scripts live in [`scratch/`](scratch/) and were executed and verified directly:

- **Core & Early Explorations:**
  - [crossing-breakthroughs.ts](scratch/crossing-breakthroughs.ts) — Level-0 VE exponents, Checkerboard $K_{A,A}$ ($S=2n$), Pairwise-Additive CRT, and both $O(N^{1/3})$ hash-join algorithms.
  - [crossing-algebra-search.py](scratch/crossing-algebra-search.py) & [weyl-crossing-rank.py](scratch/weyl-crossing-rank.py) — Brauer/Hurwitz/Weyl/VOA exact rank audits and finite-$\lambda$ crossover tables.
  - [point-plane-factor.ts](scratch/point-plane-factor.ts), [mulnet-crossing-bench.ts](scratch/mulnet-crossing-bench.ts), [octonion-crossing-demo.ts](scratch/octonion-crossing-demo.ts), [quotient-free-2adic.ts](scratch/quotient-free-2adic.ts), [prime-experiments.ts](scratch/prime-experiments.ts), [shifted-stage2-check.ts](scratch/shifted-stage2-check.ts), [weighted-tensor-check.ts](scratch/weighted-tensor-check.ts).
- **Door A (Network Lower Bounds & Compression):**
  - [door-a-mul-rank-audit.py](scratch/door-a-mul-rank-audit.py), [door-a-div-rank-audit.py](scratch/door-a-div-rank-audit.py), [door-a-crt-kernel-rank.py](scratch/door-a-crt-kernel-rank.py), [door-a-functional-cutwidth.py](scratch/door-a-functional-cutwidth.py), [door-a-tier-bounds-lp.py](scratch/door-a-tier-bounds-lp.py), [door-a-mod2-tier3-proof.py](scratch/door-a-mod2-tier3-proof.py), [door-a-tier2-subdivision-audit.py](scratch/door-a-tier2-subdivision-audit.py), [door-a-zmodn-and-tier3.py](scratch/door-a-zmodn-and-tier3.py), [door-a-loop-rank-test.py](scratch/door-a-loop-rank-test.py).
- **Door B (Crossing Algebras, Super-VOAs & 3-Way Obstructions):**
  - [door-b-exact-voa.py](scratch/door-b-exact-voa.py), [door-b-optimize-crossing.py](scratch/door-b-optimize-crossing.py), [door-b-improved-opt.py](scratch/door-b-improved-opt.py), [door-b-voa-families.py](scratch/door-b-voa-families.py), [door-b-fermion-voa-exact.py](scratch/door-b-fermion-voa-exact.py), [door-b-check-exact-new.py](scratch/door-b-check-exact-new.py), [door-b-3way-cube.py](scratch/door-b-3way-cube.py), [door-b-3way-analyze.py](scratch/door-b-3way-analyze.py), [door-b-3d-and-exact.py](scratch/door-b-3d-and-exact.py), [door-b-tcube-and-final-checks.py](scratch/door-b-tcube-and-final-checks.py), [door-b-checkerboard-fermion-audit.py](scratch/door-b-checkerboard-fermion-audit.py), [door-b-3way-voa-exhaustive.py](scratch/door-b-3way-voa-exhaustive.py), [door-b-3way-simultaneous-search.py](scratch/door-b-3way-simultaneous-search.py), [door-b-3way-algebra-and-3lvl-audit.py](scratch/door-b-3way-algebra-and-3lvl-audit.py), [door-b-crossover-exact-audit.py](scratch/door-b-crossover-exact-audit.py), [door-b-exact-3lvl-threshold.py](scratch/door-b-exact-3lvl-threshold.py), [door-b-cw-3way-crossing.py](scratch/door-b-cw-3way-crossing.py), [open1-3d-cube-contraction.py](scratch/open1-3d-cube-contraction.py).
- **Door C, Rounds 3–6 & Five Cross-Field Tracks:**
  - [door-c-adelic-one-fifth.py](scratch/door-c-adelic-one-fifth.py), [door-c-one-sixth-product-tree.py](scratch/door-c-one-sixth-product-tree.py), [door-c-smooth-composites.py](scratch/door-c-smooth-composites.py), [door-c-two-layer-audit.py](scratch/door-c-two-layer-audit.py), [door-c-cm-lucas-groups.py](scratch/door-c-cm-lucas-groups.py), [door-c-hensel-obstruction.py](scratch/door-c-hensel-obstruction.py), [door-c-rank2-triangle.py](scratch/door-c-rank2-triangle.py), [door-c-crossing-baselines.py](scratch/door-c-crossing-baselines.py), [door-c-head-to-head.py](scratch/door-c-head-to-head.py), [dir2-genus2-jacobian.py](scratch/dir2-genus2-jacobian.py), [dir4-product-tree-relations.py](scratch/dir4-product-tree-relations.py), [open2-unconditional-one-sixth.py](scratch/open2-unconditional-one-sixth.py), [open4-classgroup-derand.py](scratch/open4-classgroup-derand.py), [frontier1-self-randomizing.py](scratch/frontier1-self-randomizing.py), [frontier2-harvey-coppersmith.py](scratch/frontier2-harvey-coppersmith.py), [track1-gnfs-product-tree.py](scratch/track1-gnfs-product-tree.py), [track2-regev-exponent-lattice.py](scratch/track2-regev-exponent-lattice.py), [track3-modular-forms-isogenies.py](scratch/track3-modular-forms-isogenies.py), [track4-holonomic-factorial.py](scratch/track4-holonomic-factorial.py), [track5-carryfree-ising-tropical.py](scratch/track5-carryfree-ising-tropical.py), [optA-atg-avoidance.py](scratch/optA-atg-avoidance.py), [optA-kloosterman-conv.py](scratch/optA-kloosterman-conv.py), [path3a-classgroup-fourier.py](scratch/path3a-classgroup-fourier.py), [door1-posdef-hitting.py](scratch/door1-posdef-hitting.py), [door2-kuznetsov-spectral.py](scratch/door2-kuznetsov-spectral.py), [almost-all-l12-parity.py](scratch/almost-all-l12-parity.py), [almost-all-l12-hdiag.py](scratch/almost-all-l12-hdiag.py), [referee-audit-l12.py](scratch/referee-audit-l12.py), [paper2-cl-dlp.py](scratch/paper2-cl-dlp.py), [paper3-gnfs-l13.py](scratch/paper3-gnfs-l13.py), [`open3-native-engine/`](scratch/open3-native-engine/), [`lean/`](lean/), [`paper/`](paper/).

---

## 8. Remaining Frontier Questions

1. **Adversarial Audit, LaTeX Preprint & Lean 4 Formalization of Unconditional Almost-All Deterministic $L_N[1/2]$ Factoring:** Line-by-line independent verification of every analytic step (Harper 2012/2016 ranges, $2 \mid d$ Zone-2 check, prime-power truncation), followed by a publication-ready LaTeX preprint and Lean 4 formalization of the algebraic/peeling/expander core.
2. **Non-$\ell^2$-Decoupled Bilinear Kloosterman Cancellation ($|K_H(q; D)| < H D^{1-\delta}$ at $H = D^{1/8}$):** Breaking $O(N^{1/5})$ worst-case unconditionally requires exploiting the *joint* multiplicative structure of $m = bh$ without discarding its phase correlations.
3. **Native C++20 Deterministic GNFS (300–400+ Bits):** Pushing the C++20 engine past 300–400 bits via Block Lanczos + native deterministic GNFS.
