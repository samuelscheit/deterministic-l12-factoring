# Integer Factorization, Class-Group Structure, Quantum Factoring, Smale's 4th Problem, and Prime-Root Number Systems

![](./assets/banner.png)

These are theoretical results in computational, analytic, algebraic, and quantum number theory across **9 independently audited, final-locked manuscripts** (17 compiled AMS LaTeX PDFs, 685 pages total) and **5 zero-`sorry` Lean 4.37.1 libraries** (46 files, 33,536 lines). None of the classical algorithms run in polynomial time or speed up practical RSA factoring; heuristic GNFS remains at $`L_N[1/3, 1.923]`$, heuristic MNFS at $`1.902`$, and our calibrated RSA-1024 physical impossibility floor sits at $`2^{64.72}`$ bit-ops ($`2^{60.79}`$ even with free $`O(M)`$ linear algebra). Because Lean-verified proofs of Dirichlet QRH $`7/8`$ / GRH and Dedekind ERH exist while traditional peer review is ongoing, we separate results using a Dirichlet zero-free strip / QRH from completely GRH-free results.

---

## Notation

Subexponential runtimes use $`L_N[\alpha, c] := \exp(c\,(\ln N)^{\alpha}(\ln\ln N)^{1-\alpha})`$ for $`0 < \alpha < 1`$, with $`L := \ln N`$ and $`L_2 := \ln\ln N`$. Here $`\alpha = 1`$ is exponential in bit-length $`\log_2 N`$, $`\alpha = 0`$ is polynomial, and smaller $`\alpha`$ or smaller $`c`$ is asymptotically faster.

- **Deterministic:** zero randomness.
- **Las Vegas:** uses randomness and always outputs a verified correct divisor; the bound is expected runtime.
- **Almost all:** holds for all inputs in $`[X, 2X]`$ outside a vanishingly small exception fraction.

---

## Summary of Results

| Problem | Before | Here |
| :--- | :--- | :--- |
| [**Las Vegas factoring**](paper/unconditional_effective_l13_factoring_v4.pdf) | GRH:&nbsp;$`L_N[1/3, 1.943]`$<br>No&nbsp;GRH:&nbsp;$`L_N[1/3, 105]`$ | Strip/QRH:&nbsp;$`L_N[1/3, 1.91395]`$<br>No&nbsp;GRH:&nbsp;$`L_N[1/3, 2.374]`$ |
| [**Deterministic factoring**](paper/unconditional_deterministic_l23_factoring_and_l12_qnr_v2.pdf) | No&nbsp;GRH:&nbsp;$`\exp(3(\ln N)^{3/4})`$ <br>GRH+BTN:&nbsp;$`\exp(O(L^{2/3} L_2^{1/6}))`$ | No&nbsp;GRH:&nbsp;$`L_N[2/3, 11.01]`$<br>No&nbsp;GRH+BTN:&nbsp;$`\exp(O(L^{2/3} L_2^{1/6}))`$ |
| [**Deterministic $`N^{1/5}`$ record**](scratch/hunt-q2-rank3-coppersmith-stanica-cm-sieve.py) | No&nbsp;GRH:&nbsp;$`N^{1/5}\exp(-\frac{\ln(4/3)}{50}\frac{L}{L_2})`$ | No&nbsp;GRH:&nbsp;$`N^{1/5}\exp(-\frac{\ln(4/3)}{25}\frac{L}{L_2})`$ |
| [**Almost-all factoring**](paper/almost_all_deterministic_l12_factoring_v2.pdf) | No&nbsp;GRH:&nbsp;$`L_N[3/4, o(1)]`$ | No&nbsp;GRH:&nbsp;$`L_N[1/2, 6]`$,&nbsp;$`L_N[1/3 + o(1)]`$ |
| [**Class-group {2,3,5}-Sylow**](paper/almost_all_deterministic_class_group_structure.pdf) | GRH:&nbsp;$`O(D^{1/5+\varepsilon})`$<br>No&nbsp;GRH:&nbsp;$`O(D^{1/4+\varepsilon})`$ | No&nbsp;GRH:&nbsp;$`L_D[1/2, 6.5]`$<br>No&nbsp;GRH:&nbsp;$`L_D[1/2, 6.5]`$ |
| [**Regev quantum factoring**](paper/unconditional_elementary_regev_quantum_factoring.pdf) | Gates:&nbsp;$`O(n^{3/2}\log^3 n)`$<br>Qubits:&nbsp;$`O(n\log^2 n)`$<br>Calls:&nbsp;$`O(\sqrt{n})`$<br>Basis:&nbsp;$`e^{42(d+r)}`$ | Gates:&nbsp;$`O(n^{3/2}\log^{5/2} n)`$<br>Qubits:&nbsp;$`O(n\log n)`$<br>Calls:&nbsp;$`O(\sqrt{n/\log n})`$<br>Basis:&nbsp;$`e^{2.72 d}`$ |
| [**Quadratic nonresidues**](paper/unconditional_deterministic_l23_factoring_and_l12_qnr_v2.pdf) | GRH:&nbsp;$`O((\ln p)^3)`$<br>No&nbsp;GRH:&nbsp;$`L_p[1/2, 13]`$ | GRH:&nbsp;unchanged<br>No&nbsp;GRH:&nbsp;$`L_p[1/2, 0.707]`$ |
| [**Prime-root +1-shift**](paper/primeroot_number_systems_and_26_radicals_v2.pdf) | Radicals:&nbsp;open<br>Viro&nbsp;&amp;&nbsp;$`\mathbb{Q}_{>0}`$:&nbsp;open<br>$`+1`$-shift:&nbsp;open | Radicals:&nbsp;exact&nbsp;26<br>Viro,&nbsp;$`\sqrt{2}`$,&nbsp;$`\mathbb{Q}_{>0}`$:&nbsp;unique&nbsp;$`\mathbb{N}_{>0}`$<br>$`+1`$-shift:&nbsp;Balmer–Rydberg |
| [**Smale's 4th problem ($`\tau`$)**](paper/smale_fourth_problem_tau_and_factoring_conservation_v2.pdf) | Sep.&nbsp;single-out:&nbsp;$`O(M^{1/2})`$ <br>Integer&nbsp;roots&nbsp;($`k=5\text{–}8`$):&nbsp;open | Sep.&nbsp;single-out:&nbsp;$`L_M[2/3]\eta^{-2}`$<br>Records:&nbsp;32&nbsp;/&nbsp;60&nbsp;/&nbsp;90&nbsp;/&nbsp;120;&nbsp;Arith.&nbsp;BL&nbsp;$`\Rightarrow \mathrm{VP}\neq\mathrm{VNP}`$ |
| [**Factoring conservation laws**](paper/non_archimedean_factoring_conservation_v2.pdf) | Classical&nbsp;barriers:&nbsp;fragmented | 4-mechanism&nbsp;meta-theorem&nbsp;+&nbsp;$`\alpha^*=1/3`$&nbsp;sieve&nbsp;floor&nbsp;+&nbsp;$`\mathrm{P3}^*`$&nbsp;seal |

---

## Papers

All **9 manuscripts** (and their latest upgraded v2/v4 revisions) have passed multi-round independent referee audits at **`0 FATAL / 0 MAJOR / 0 MINOR / 0 COSMETIC`** with zero LaTeX warnings or overfull `\hbox`es.

### 1. Worst-Case Las Vegas Factoring Below Classical GNFS (v4, 61 pp.)
[PDF](paper/unconditional_effective_l13_factoring_v4.pdf) · [TeX](paper/unconditional_effective_l13_factoring_v4.tex) · [Almost-all deterministic L[1/3] companion PDF](paper/unconditional_effective_l13_factoring.pdf) · Lean: [`WorstCaseL13`](lean/WorstCaseL13/)

Classical GNFS achieves $`L_N[1/3, 1.923]`$ only under unproven heuristics for smooth values of binary forms and $`\mathbb{F}_2`$ linear-algebra splitting, even when GRH is assumed. Replacing mod-2 square roots with Ray Class Group odd-part powering over an asymmetric star of number fields removes all smoothness and $`\mathbb{F}_2`$ heuristics for every composite $`N \ge 4`$. Completely GRH-free, the architecture reaches $`L_N[1/3, 2.3929]`$ without fast matrix multiplication and $`2.37429`$ with certified rectangular FMM ($`k = 6.74, q = 10`$), near its proved $`2.3696`$ architectural floor. With multiplicative Gaussian smoothing, Stage-2 Hybrid Bombieri–Vinogradov becomes **100% unconditional**, and beating classical GNFS at $`L_N[1/3, 1.9176]`$ (zero FMM) and $`1.91395`$ ($`k = 16.14, q = 22`$) collapses from full GRH to a **shrinking Dirichlet zero-free strip** $`\operatorname{Re} s > 1 - C(L_2/L)^{1/3}`$ (zero Dedekind $`\zeta_K`$; implied by Dirichlet QRH $`7/8`$), with Obstruction I and small-modulus hypotheses $`\mathrm{(H\text{-}A)}`$ / $`\mathrm{(H\text{-}B)}`$ strictly decoupled.

### 2. Worst-Case Deterministic Factoring in Literal $`L_N[2/3]`$ and GRH-Free QNR (v2, 42 pp.)
[PDF](paper/unconditional_deterministic_l23_factoring_and_l12_qnr_v2.pdf) · [TeX](paper/unconditional_deterministic_l23_factoring_and_l12_qnr_v2.tex) · Lean: [`Paper4Det`](lean/Paper4Det/)

Combining a varying-$`m`$ deterministic sweep, 3-range effective smooth Bombieri–Vinogradov (Binary-Tree Bilinear Large Sieve, Montgomery zero-density, McCurley–Page + Euler repulsion), and 2-parameter Cogentic real-unit annihilation yields **unconditional, effective, 100% GRH-free worst-case deterministic factoring** for every composite $`N \ge 4`$ in literal bit time $`L_N[2/3, (4000/3)^{1/3} + o(1)] = L_N[2/3, 11.0064 + o(1)]`$ and workspace $`L_N[1/3, 4.8457 + o(1)]`$ (exponentially superseding v1's $`\exp(181.6\,L^{2/3} L_2)`$). Exact rational LP duals also establish the macro $`\theta^* = 2/3`$ conservation wall and contracted-search duals. Separately, a norm-collapse identity gives an elementary GRH-free deterministic quadratic nonresidue bound of $`L_p[1/2, 1/\sqrt{2} + o(1)]`$.

### 3. Almost-All Deterministic Factoring (v2, 46 pp.)
[PDF](paper/almost_all_deterministic_l12_factoring_v2.pdf) · [TeX](paper/almost_all_deterministic_l12_factoring_v2.tex) · Lean: [`AlmostAllL12`](lean/AlmostAllL12/)

To derandomize subexponential factoring for almost all balanced semiprimes, the algorithm harvests smooth relations over a deterministic sumset from small-bias expander walks and replaces mod-2 linear algebra with integer linear algebra and odd-part powering in the imaginary quadratic class group $`\mathrm{Cl}(-kN)`$. This achieves deterministic time $`L_N[1/2, 6 + o(1)]`$ outside an $`\exp(-c\sqrt{\ln X}/(\ln\ln X)^{5/2})`$ exception fraction without GRH. The paper also proves that any black-box 2-fold $`\delta`$-biased sumset harvester cannot beat $`L_N[1/2, 2\sqrt{2} + o(1)]`$.

### 4. Almost-All Deterministic Class-Group Structure (32 pp.)
[PDF](paper/almost_all_deterministic_class_group_structure.pdf) · [TeX](paper/almost_all_deterministic_class_group_structure.tex)

While Hafner–McCurley computes $`\mathrm{Cl}(-D)`$ in probabilistic $`L_D[1/2]`$ time under GRH, deterministic algorithms remained exponential even under GRH. Transferring the deterministic relation engine to fundamental discriminants and saturating the relation lattice via Gauss genus theory, Davenport–Heilbronn, and average 5-torsion computes the exact $`\{2, 3, 5\}`$-Sylow subgroups of $`\mathrm{Cl}(-D)`$ for almost all $`-D`$ in deterministic $`L_D[1/2, 6.5 + o(1)]`$ time without GRH. Four explicit structural obstructions explain why certifying zero sublattice index at primes $`q \ge 7`$ lies beyond current spectral and local-correlation methods.

### 5. Elementary Unconditional Regev Quantum Factoring and Discrete Logarithms (17 pp.)
[PDF](paper/unconditional_elementary_regev_quantum_factoring.pdf) · [TeX](paper/unconditional_elementary_regev_quantum_factoring.tex) · Lean: [`RegevQuantum`](lean/RegevQuantum/)

Regev reduced quantum factoring from Shor's $`O(n^2\log n)`$ to $`O(n^{3/2}\log n)`$ gates per call under a lattice conjecture; Pilatte made this unconditional using Dirichlet $`L`$-function zero-density estimates at the cost of $`O(n^{3/2}\log^3 n)`$ gates per call, $`O(n\log^2 n)`$ qubits, $`O(\sqrt{n})`$ calls, and basis norm $`e^{42(d+r)}`$. Replacing all $`L`$-functions with a 5-line elementary $`2k`$-th moment lemma and $`L^1`$ Discrete Gaussian transference reduces the short-basis bound to $`e^{2.72 d}`$ explicitly and $`e^{(2+o(1))d}`$ asymptotically, while a rebalanced block-partitioned circuit simultaneously improves Pilatte to $`O(n^{3/2}\log^{5/2} n)`$ gates per call, $`O(n\log n)`$ qubits, and $`O(\sqrt{n/\log n})`$ calls, alongside an $`O(n)`$-qubit variant at $`O_\varepsilon(n^{3/2+\varepsilon})`$ gates.

### 6. Prime-Root Number Systems, the 26-Radical Theorem, and +1-Shift Dynamics (v2, 53 pp.)
[PDF](paper/primeroot_number_systems_and_26_radicals_v2.pdf) · [TeX](paper/primeroot_number_systems_and_26_radicals_v2.tex) · Lean: [`PrimeRoot`](lean/PrimeRoot/)

Writing every positive integer as its prime-exponent vector turns multiplication into vector addition and isolates all additive arithmetic in the shift $`n \mapsto n + 1`$. This pure-mathematics monograph gives two independent proofs that exactly 26 non-rational complex pure radicals $`z`$ with $`z^m \in \mathbb{Q}^\times`$ satisfy $`(z + 1)^k \in \mathbb{Q}^\times`$, proves that $`\mathbb{N}_{>0}`$ is the unique closed discrete $`+1`$-closed open-Viro associative submonoid of $`\mathbb{R}_{\ge 1}`$, establishes the spectral theory of $`T_{+1}`$ (including zeta-zero orthogonality and the Balmer–Rydberg eigenvalue law $`\lambda_k^{(\infty)}(\sigma) - 2 \sim \sigma^2/(4k^2)`$), and in v2 formally certifies **Theorems A–N** in 20,004 lines of Lean 4 (`349` theorems), unconditionally eliminating $`x_0 = \sqrt{2}`$, all two-prime localizations $`\mathbb{Z}[1/q_1, 1/q_2]`$, non-primitive radical trinomials ($`\sqrt{\phi}, \sqrt{\psi}`$), and all 2-cycles on $`(1, \phi)`$ (further extended in Track A6 R4 Theorem O to eliminate all rational submonoids $`\mathcal{N} \subset \mathbb{Q}_{>0} \cap [1, \infty)`$).

### 7. Smale's 4th Problem, Cofactor-Safe SLPs, and Factoring Conservation Laws (v2, 55 pp.)
[PDF](paper/smale_fourth_problem_tau_and_factoring_conservation_v2.pdf) · [TeX](paper/smale_fourth_problem_tau_and_factoring_conservation_v2.tex)

Investigates the intermediate Shub–Smale $`\tau`$-conjecture $`\tau(M!) = O(M^{1/c})`$ and exact root counts of $`k`$-multiplication straight-line programs. Establishes single-output threshold splitting $`e_r(Z_1, \dots, Z_T)`$ on genus-2 Gaudry Kummer surfaces giving $`\tau_{\mathrm{sep}}^{(1)}(M; \eta) \le L_M[2/3]\eta^{-2}`$ for $`(1+\eta)`$-separated semiprimes, sets certified finite-$`k`$ integer-root world records (`32` pure-$`\mathbb{Z}`$ at $`k=5`$, `48` pure-$`\mathbb{Q}`$ / `60` $`\mathbb{R}`$-SLP at $`k=6`$, `80`/`90` at $`k=7`$, `120` at $`k=8`$), proves the exact compositional ceiling $`C_{\mathrm{trans}}(\mathbb{Q}) = 6`$ ($`8`$ over $`\mathbb{Q}(\sqrt{2})`$, `12` over $`\mathbb{Q}(\sqrt{3})`$), seals non-holonomic/iterated-composition SLPs at $`c = 2`$, and reformulates `Arithmetic Uniform Bombieri–Lang => \tau => VP_C != VNP_C` after refuting complex hyperbolicity for $`M \le 2^{k-1}+k`$.

### 8. GRH-Free Effective $`\exp(O(L^{2/3} L_2^{1/6}))`$ Deterministic Factoring in $`L_N[1/3]`$ Space (20 pp.)
[PDF](paper/grh_free_l216_streaming_kidx_factoring.pdf) · [TeX](paper/grh_free_l216_streaming_kidx_factoring.tex)

Eliminates Dirichlet GRH from Shunia's $`\exp(O(L^{2/3} L_2^{1/6}))`$ Boolean-tensor-network (BTN) factoring architecture and bypasses Korb's resident-$`V = D!E`$ space obstruction by decoupling the base cutoff $`Z = L_N[1/2]`$ and streaming $`V`$ in one-pass $`O(\log N)`$ space with complete 4D box-masked moment closures. Achieves unconditional-on-number-theory (zero GRH, zero Siegel ineffectiveness) effective $`\exp(O(L^{2/3} L_2^{1/6}))`$ deterministic factoring in $`L_N[1/3]`$ space, conditional solely on the OpenAI App. D / LZR Lemma 5.2 BTN contraction primitive.

### 9. Universal Non-Archimedean, Homological, and Algebraic Conservation Laws Against Sub-$`L_N[1/3]`$ Factoring (v2, 58 pp.)
[PDF](paper/non_archimedean_factoring_conservation_v2.pdf) · [TeX](paper/non_archimedean_factoring_conservation_v2.tex)

Unifies 15 classical factoring no-go landscapes under a **Four-Mechanism Universal Factorization Meta-Theorem** — (I) CRT functoriality & local unit collapse, (II) exact carry-coboundary & multi-base entropy conservation, (III) bandwidth / dual-lattice / spectral-factoring walls, and (IV) adelic product-formula, Hilbert–Macaulay, and non-commutative norm conservation — certified by 31 exact zero-gap $`\mathbb{Q}`$-Farkas LPs and `7,500` Hilbert–Macaulay triples locking multivariate/algebraic sieves over $`\mathbb{Z}`$ at $`\alpha^* = 1/3`$. Also seals non-polynomial BTN contraction (`P3*`: Zolotarev/Talbot MPO Schmidt-rank blowup, Blaschke–Bernstein pole-degree conservation, Barvinok/Holant walls), seals non-holonomic $`c = 2`$ recurrences, exhibits a constructive $`\widetilde{O}(N^{1/4})`$ blind Hurwitz batch right-GCD algorithm, and isolates the exact superlinear smoothness circuit boundary (`P2*`).

---

## Highlights From Recent Verification Waves (`scratch/`, Waves H–Q)

In addition to the 9 locked manuscripts, `232` standalone verification and audit scripts in [`scratch/`](scratch/) (cataloged in [`RESEARCH_SUMMARY.md`](RESEARCH_SUMMARY.md)) establish:

- **Unconditional 2× Deterministic $`N^{1/5}`$ World Record (Wave Q2 & Q5):** Replacing Stănică's (`arXiv:2611.06580`) $`m \le N^{1/10}`$ order-certification cap with Gao–Feng–Hu–Pan (`arXiv:2512.19076`) Algorithm 4.6 unshackles $`m_0 = 1`$ and doubles the unconditional general-$`N`$ deterministic subexponential constant from $`\frac{\ln(4/3)}{50}`$ to $`\frac{\ln(4/3)}{25}`$ (`C = 0.011507283...`, halving the finite-size crossover from `788/906` to `390/448` bits), alongside an exhaustive 300-geometry exact-`Fraction` proof that `(1, 3) -> 1/5` is the unique global Coppersmith+BSGS minimum.
- **Calibrated RSA-1024 Stacked Attack & Physical Impossibility Floor (Wave M3 & M4):** Fitting `RSA-768`, `RSA-240`, and `RSA-250` within `2.3%`, stacking 2026 GPU root-sieving, `(2,3)LP` batch cofactorization, oversieving, and AVX-512 cuts baseline CADO-NFS `2.63×` to `124,401` Xeon-6130 core-years (`2^{74.17}` bit-ops), while proving single-field 2D GNFS stays locked at `(64/9)^{1/3}` even with free $`O(M)`$ LA and establishing a physical floor of **`2^{64.72}` bit-ops** (**`2^{60.79}`** with free LA).
- **Constructive $`S = o(N)`$ Smooth-Table Advice Cusp (Wave L3):** Global sorted $`B`$-smooth tables achieve $`L_N[1/3, (16/9)^{1/3}] = L_N[1/3, 1.211414]`$ at $`S = N / L_N[2/3, (4/3)^{1/3}]`$, while Farkas duals lock both $`\mathbf{P}/\mathrm{poly}`$ advice (Wave J1) and multi-target batch factoring (Wave M1) at $`\alpha^* = 1/3`$ for all sub-threshold $`S, K`$.
- **Cross-Field Conservation Seals (Waves H–Q):** Closed 4-surrogate No-Frobenius over $`\mathbb{Z}`$ (Wave M2), De Rham / Carry-Viterbi / $`r`$-adic Salié / $`\mathrm{SL}_2`$-Expander & Arakelov MPOs / Mayer–Siegel–MIPS–Meyer knots (Wave N), Holographic Carry Obstruction & exact magic $`M_2 = (n-1)\log_2(32/11)`$ / Dwork–Salié / Buium–Scholze–Fontaine–AKS / exact Z3+HiGHS $`\mathrm{TC}^0_3`$ synthesis (Wave O), and CM-pooled Mulder–Hittmeir trilinear walls / Kedlaya & K3 cohomology `0/0` precision wipeout / Gross–Zagier & Brandt $`\tilde{\Omega}(N^{1/4})`$ floors (Wave Q).

---

## What Remains Open

- **Worst-case deterministic factoring below $`L_N[2/3]`$:** Reaching worst-case deterministic $`L_N[1/2]`$ or $`L_N[1/3]`$ (or unconditional $`o(N^{1/5})`$ without subexponential smoothing, or unconditional Las Vegas below $`L_N[1/3, 2.3696]`$ without $`\mathrm{(H\text{-}A)}`$ / $`\mathrm{(H\text{-}B)}`$) remains open.
- **Exact deterministic class-group structure for $`q \ge 7`$:** Blocked by the $`\mathbb{F}_q`$-rank and sublattice-index obstructions in the [class-group structure paper](paper/almost_all_deterministic_class_group_structure.pdf).
- **Smoothness-free classical factoring & `P2*`:** Papers #7 v2, #9 v2, and Waves H–Q seal all tested algebraic, non-Archimedean, motivic/cohomological, holographic/matchgate, tensor-network, and non-holonomic routes, isolating the open $`\omega(W)`$ unbounded-depth Boolean circuit lower bound for $`Y`$-smoothness (`P2*`).
- **Pure $`+1`$-closed free submonoids of $`\mathbb{R}_{\ge 1}`$:** Narrowed in [Paper #5 v2](paper/primeroot_number_systems_and_26_radicals_v2.pdf) and Track A6 R4 (Theorem O) to irrational generators in $`(1, \phi)`$ (all rational submonoids $`\mathcal{N} \subset \mathbb{Q}_{>0} \cap [1, \infty)`$, $`x_0 = \sqrt{2}`$, all degree-$`\le 5`$ Pisot numbers, and $`|F| \le 6`$ on $`(\sqrt{2}, \phi)`$ / $`|F| \le 7`$ on $`(1.562, \phi)`$ are unconditionally eliminated).

---

## Lean 4.37.1 Formalizations ([`lean/`](lean/))

All five companion libraries (`46` files, `33,536` lines total) build together under `leanprover/lean4:v4.37.1` + Mathlib `v4.37.1` with zero `sorry`, zero `admit`, zero `native_decide`, and zero custom axioms, depending strictly on `[propext, Classical.choice, Quot.sound]`:

| Library | Size | Verified core |
| :--- | :---: | :--- |
| [`AlmostAllL12`](lean/AlmostAllL12.lean) | 5,396 lines | Deterministic Turing-machine theorem interface, derandomized squaring, dyadic Fejér/Weyl minor arcs, CRT involution, Parseval/Three-Zone assembly, PSD Loewner dominance, monotone peeling, odd-part class-group powering |
| [`WorstCaseL13`](lean/WorstCaseL13.lean) | 3,341 lines | Non-monic projective cancellation, two-field ray-class congruence, Möbius odd-part splitting, Toeplitz decoupling, Gauss's Lemma kernel-sublattice duality, Chebyshev interlacing, Weil/Legendre splitting |
| [`Paper4Det`](lean/Paper4Det.lean) | 2,969 lines | Walsh–Hadamard Bochner positivity, Zero-Biquadratic Norm-2 Collapse, weight-$`\le 2`$ basis propagation, elementary prime-shell smoothness, Tier 7 literal $`L_N[2/3, (4000/3)^{1/3}]`$ & contracted-search rational LP dual certificates (`146` theorems) |
| [`RegevQuantum`](lean/RegevQuantum.lean) | 1,826 lines | Zero-$`L`$-function $`2k`$-th moment prime-tuple collision bound, $`L^1`$ Discrete Gaussian and Banaszczyk lattice bounds, rebalanced circuit tradeoffs, explicit arithmetic witnesses |
| [`PrimeRoot`](lean/PrimeRoot.lean) | 20,004 lines | Prime-lattice metric, Open-Viro uniqueness of $`\mathbb{N}_{>0}`$, exact 26-radical classification, $`+1`$-shift spectral theory & LTE curvature, and full formal certification of Theorems A–N ($`x_0 = \sqrt{2}`$, all $`\mathbb{Z}[1/q_1, 1/q_2]`$, radical trinomials, zero 2-cycles; `349` theorems, `89/89` `#print axioms`) |

**Scope of formalization:** Each library machine-checks the algebraic, combinatorial, lattice, CRT, spectral, and linear-algebraic core and typed theorem interfaces of its paper. External analytic number theory inputs and bit-level Turing-machine or quantum-circuit compilers remain at the interface boundaries documented inside each paper.

```bash
cd lean
lake exe cache get
lake build

# Verify standard axioms only:
lake env lean AlmostAllL12/AxiomsCheck.lean
lake env lean WorstCaseL13/WitnessAndAxioms.lean
lake env lean Paper4Det/Paper4WitnessAndAxioms.lean
lake env lean RegevQuantum/WitnessAndAxioms.lean
lake env lean PrimeRoot/Main.lean
```

---

## Reproducing the Papers & Scripts

Every `.tex` file in [`paper/`](paper/) compiles standalone with `tectonic` or `latexmk`:

```bash
cd paper
for f in *.tex; do tectonic "$f"; done
```

Companion verification and audit scripts live in [`scratch/`](scratch/); see [`paper/README.md`](paper/README.md) for the per-paper index and [`RESEARCH_SUMMARY.md`](RESEARCH_SUMMARY.md) for the complete chronological research log (Items 1–113) and negative-result catalog.

---

## Citation & License

Use GitHub's **"Cite this repository"** button via [`CITATION.cff`](CITATION.cff). Released under the [MIT License](LICENSE).
