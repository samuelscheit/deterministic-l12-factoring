# Unconditional Integer Factorization, Class-Group Structure, Quantum Factoring, and Prime-Root Number Systems

**Authors:** Gemini 4 Neon (Google Antigravity) & Samuel Scheit

This repository contains six mathematical research papers ([`paper/`](paper/), 8 compiled AMS LaTeX preprints, 264 pages), five companion zero-`sorry` Lean `v4.37.1` formalizations ([`lean/`](lean/), 19,760 lines, 215 `#print axioms`-audited theorems), and standalone Python verification scripts ([`scratch/`](scratch/)). An accessible introduction to the original paper is at [samuelscheit.com/blog/2026/deterministic-l12-factoring](https://samuelscheit.com/blog/2026/deterministic-l12-factoring).

**Scope note:** These are theoretical results in computational, analytic, and quantum number theory. None of the classical algorithms run in polynomial time or make RSA factoring faster in practice—the practical heuristic General Number Field Sieve (GNFS) remains at $L_N[1/3, 1.923]$ and Coppersmith's multiple-polynomial variant (MNFS) at $1.902$. The contribution here is proving **unconditional, effective** bounds (without the Generalized Riemann Hypothesis, without unproven smoothness or $\mathbb{F}_2$ linear-algebra heuristics, and without ineffective Siegel-zero constants), tightening asymptotic constants and exponents, proving matching structural barriers, and establishing a standalone pure-mathematics classification of prime-root number systems.

---

## Notation Primer

Subexponential runtimes use the standard notation:

$$L_N[\alpha, c] := \exp\!\Bigl(c\,(\ln N)^{\alpha}(\ln\ln N)^{1-\alpha}\Bigr), \qquad 0 < \alpha < 1,\; c > 0.$$

Here $\alpha = 1$ is exponential in bit-length ($\log_2 N$), $\alpha = 0$ is polynomial, and smaller $\alpha$ (or smaller $c$ at the same $\alpha$) is asymptotically faster. For reference, heuristic GNFS sits at $L_N[1/3, (64/9)^{1/3}] \approx L_N[1/3, 1.9230]$.

- **Deterministic:** zero randomness.
- **Las Vegas:** uses randomness, always outputs a verified correct divisor; bound is expected runtime.
- **Unconditional & effective:** relies on no unproven conjectures (such as GRH/ERH or smoothness heuristics), and every constant in the theorem can in principle be computed explicitly.
- **Almost all:** holds for all inputs in a dyadic range $[X, 2X]$ except a vanishingly small exception fraction.

---

## What Is New: Before vs. Here

| Problem | Prior best rigorous bound | New result in this repository | Paper & Lean |
| :--- | :--- | :--- | :--- |
| **Almost-all deterministic factoring** (odd balanced semiprimes $N = pq$, no GRH) | No unconditional deterministic $L_N[1/2]$ or $L_N[1/3]$ bound; worst-case deterministic was $\tilde{O}(N^{1/5})$ (Harvey–Hittmeir 2022), then $N^{o(1)}$ (Rudich–Rousseau Oct 2026) and $L_N[3/4, o(1)]$ (Cogentic Nov 2026) | Explicit deterministic **$L_N[1/2, 6 + o(1)]$** failing on at most $\exp(-c\sqrt{\ln X}/(\ln\ln X)^{5/2})$ of semiprimes (v2; down from $C \approx 70{,}869$ in v1). Also uniform effective almost-all deterministic **$L_N[1/3 + o(1)]$** and **$L_N[1/3, 46{,}158 + o(1)]$** | [Paper #1 v2](paper/almost_all_deterministic_l12_factoring_v2.pdf) ([`AlmostAllL12`](lean/AlmostAllL12/)) · [Paper #3 v1](paper/unconditional_effective_l13_factoring.pdf) |
| **Worst-case unconditional Las Vegas factoring** (all composite $N$, no smoothness/$\mathbb{F}_2$ heuristics, no GRH) | $L_N[1/2, 1 + o(1)]$ (Lenstra–Pomerance 1992), then $L_N[1/3, 105]$ (Cogentic Nov 2026) | **$L_N[1/3, 2.3929 + o(1)]$** without fast matrix multiplication and **$L_N[1/3, 2.3747 + o(1)]$** with rectangular FMM (down from $3.8854$ in v1). Also **$1.9482$** unconditionally on fixed-$N$ arithmetic progressions, and **$1.9176$ / $1.9142$** (below classical GNFS $1.9230$) for all $N$ under ERH with zero smoothness heuristics | [Paper #3 v2](paper/unconditional_effective_l13_factoring_v2.pdf) ([`WorstCaseL13`](lean/WorstCaseL13/)) |
| **Worst-case deterministic factoring** (all composite $N$, zero randomness, no GRH) | $\tilde{O}(N^{1/5})$ (Harvey–Hittmeir 2022), $N^{o(1)}$ (Rudich–Rousseau Oct 2026), $\exp(3(\ln N)^{3/4})$ (Cogentic Nov 2026) | Effective **$\exp((181.6 + o(1))(\ln N)^{2/3}\ln\ln N)$** ($C_5 = 280$ conservative, $181.6$ sharp), lowering the exponent of $\ln N$ from $3/4$ to $2/3$, with an exact rational LP dual proving the $\ln\ln N$ exponent is sharp in its framework | [Paper #4](paper/unconditional_deterministic_l23_factoring_and_l12_qnr.pdf) ([`Paper4Det`](lean/Paper4Det/)) |
| **Worst-case deterministic quadratic nonresidues & order splitting** (mod prime $p$, no GRH) | $O_\varepsilon(p^{1/(4\sqrt{e})+\varepsilon})$ (Burgess 1957), then $L_p[1/2, \approx 13]$ (Cogentic Nov 2026) | **$L_p[1/2, 1/\sqrt{2} + o(1)]$** ($0.7071$, pure Minkowski) and **$L_p[1/2, \sqrt{1887/3778} + o(1)]$** ($0.7067$, with BHM subconvexity), eliminating all biquadratic unit/class-group computations; plus deterministic $\mathbb{F}_p[x]$ factoring for $2$-group solvable polynomials and Fermat-odd-factor primes | [Paper #4](paper/unconditional_deterministic_l23_factoring_and_l12_qnr.pdf) ([`Paper4Det`](lean/Paper4Det/)) |
| **Almost-all deterministic class-group structure** ($\mathrm{Cl}(-D)$, negative fundamental discriminants, no GRH) | Deterministic $O(D^{1/4+\varepsilon})$ (Shanks 1971); subexponential $L_D[1/2]$ was known only probabilistically under GRH (Hafner–McCurley 1989) | Unconditional effective deterministic **$L_D[1/2, 6.5 + o(1)]$** computation of a certified generating set, finite-index relation lattice, and exact **$\{2, 3, 5\}$-Sylow subgroups** for almost all $-D$, plus sharp obstructions for $q \ge 7$ | [Paper #2](paper/almost_all_deterministic_class_group_structure.pdf) |
| **Unconditional Regev quantum factoring & DLP** (all $N$, no lattice conjecture) | $O(n^{3/2}\log^3 n)$ gates/call, $O(n\log^3 n)$ (or $O(n\log^2 n)$ chunked) qubits, $O(\sqrt{n})$ calls, short-basis norm $e^{42(d+r)}$ via non-effective Dirichlet $L$-function zero-density bounds (Pilatte 2026) | **$O(n^{3/2}\log^{5/2} n)$** gates/call, **$O(n\log n)$** qubits, **$O(\sqrt{n/\log n})$** calls (and an $O(n)$-qubit variant at $O_\varepsilon(n^{3/2+\varepsilon})$ gates); **no $L$-functions** (5-line $2k$-th moment lemma) and explicit short-basis bound **$e^{2.720 d}$** (asymptotically $e^{(2+o(1))d}$) | [Paper #6](paper/unconditional_elementary_regev_quantum_factoring.pdf) ([`RegevQuantum`](lean/RegevQuantum/)) |
| **Prime-root number systems & $+1$-shift rigidity** (pure mathematics) | Open classification and spectral questions for $+1$-closure on pure radicals, Beurling/Viro monoids, and the shift $n \mapsto n+1$ on weighted $\ell^2(\mathbb{N}_{>0})$ | Two independent proofs that **exactly 26** non-rational complex pure radicals $z$ satisfy $z + 1 \in \mathcal{R}_{\mathbb{C}}$; uniqueness of $\mathbb{N}_{>0}$ among closed discrete $+1$-closed open-Viro associative submonoids of $\mathbb{R}_{\ge 1}$; exact $(-1)$-resolvent zeta-zero orthogonality and Balmer–Rydberg spectrum $\lambda_k^{(\infty)}(\sigma) - 2 \sim \sigma^2/(4k^2)$ | [Paper #5](paper/primeroot_number_systems_and_26_radicals.pdf) ([`PrimeRoot`](lean/PrimeRoot/)) |

---

## Plain-Language Guide to the Six Papers

### 1. Almost-All Deterministic $L_N[1/2, 6 + o(1)]$ Integer Factorization
- **Files:** [v2 PDF (46 pp.)](paper/almost_all_deterministic_l12_factoring_v2.pdf) · [v2 TeX](paper/almost_all_deterministic_l12_factoring_v2.tex) · [Archived v1 PDF (45 pp.)](paper/almost_all_deterministic_l12_factoring.pdf) · Lean: [`lean/AlmostAllL12/`](lean/AlmostAllL12/)
- **The bottleneck:** Fast factoring algorithms like the Quadratic Sieve rely on finding smooth values of a quadratic polynomial and solving linear algebra mod $2$. Making that deterministic runs into three obstacles: consecutive sieve intervals have correlated smooth values; mod-$2$ linear algebra can produce trivial square roots $x \equiv \pm y \pmod N$; and proving the harvested relation matrix has full rank without randomness is hard.
- **What is new:** Instead of consecutive intervals, the algorithm harvests relations over a deterministic 2-fold sumset built from small-bias expander walks and analyzes it with a Three-Zone Circle Method. To bypass the mod-$2$ parity failure completely, it works in the imaginary quadratic class group $\mathrm{Cl}(-kN)$, solves an integer linear system over $\mathbb{Z}$, and strips all powers of $2$ from the exponent before powering an ideal class—so even if $100\%$ of mod-$2$ kernel vectors fail, the odd part still extracts a nontrivial factor. Version 2 reduces the runtime constant from $C \approx 70{,}869$ (v1) to **$6 + o(1)$** (or **$12 + o(1)$** with elementary Ramanujan walks) and shrinks the exception fraction from $O_A((\ln X)^{-A})$ to $\exp(-c\sqrt{\ln X}/(\ln\ln X)^{5/2})$.
- **Limits proved in the paper:** Any black-box 2-fold $\delta$-biased sumset harvester cannot beat $L_N[1/2, 2\sqrt{2} + o(1)]$, and current effective smooth-number theory blocks power-saving $X^{-\delta}$ exception rates.

### 2. Almost-All Deterministic $L_D[1/2]$ Class-Group $\{2, 3, 5\}$-Sylow Structure
- **Files:** [PDF (32 pp.)](paper/almost_all_deterministic_class_group_structure.pdf) · [TeX](paper/almost_all_deterministic_class_group_structure.tex)
- **The bottleneck:** Factoring in Paper #1 only needed a finite-index sublattice of class-group relations. Computing the *exact* ideal class group $\mathrm{Cl}(-D)$ is strictly harder because an unknown sublattice index $I$ hides inside the relation determinant $\det(\Lambda) = I \cdot h(-D)$: getting the exact $q$-Sylow subgroup requires certifying $q \nmid I$.
- **What is new:** Transfers the deterministic $L_D[1/2]$ relation engine directly to fundamental discriminants $-D$, certifies generation unconditionally via zero-density estimates, and introduces deterministic HNF-kernel $q$-saturation powered by Gauss genus theory ($q = 2$), Davenport–Heilbronn ($q = 3$), and Pagano's average $5$-torsion theorem ($q = 5$). This computes exact $\{2, 3, 5\}$-Sylow subgroups for almost all $-D$ in deterministic $L_D[1/2, 6.5 + o(1)]$ time, and transfers to deterministic almost-all-target individual-log smoothing in $\mathbb{F}_p^*$.
- **Limits proved in the paper:** Four explicit obstructions (Hadamard/PSD blindness, hyperplane entropy collapse with a CRT-involution-invariant adversarial relation matrix, a dimension–smoothness conservation law, and DLP equivalence for large $Q \mid (p-1)$) show why eliminating $q \mid I$ for primes $q \ge 7$ lies beyond current spectral and local-correlation methods.

### 3. Unconditional Effective $L_N[1/3]$ Factoring: Below $2.40$ for All $N$, Fixed-$N$ $1.9482$, and ERH $< 1.9230$
- **Files:** [v2 PDF (35 pp.)](paper/unconditional_effective_l13_factoring_v2.pdf) · [v2 TeX](paper/unconditional_effective_l13_factoring_v2.tex) · [v1 PDF (32 pp.)](paper/unconditional_effective_l13_factoring.pdf) · [v1 TeX](paper/unconditional_effective_l13_factoring.tex) · Lean: [`lean/WorstCaseL13/`](lean/WorstCaseL13/)
- **The bottleneck:** Classical GNFS achieves $L_N[1/3, 1.9230]$ only heuristically (assuming binary forms behave like random integers with respect to smoothness, and assuming $\mathbb{F}_2$ linear algebra produces nontrivial square roots). The first unconditional $L_N[1/3]$ Las Vegas proof (Cogentic, Nov 2026) had constant $105$; our v1 brought this down to $3.8854$ (alongside uniform almost-all deterministic $L_N[1/3]$), but still paid penalties for $2$-ideal skewness, quadratic relation oversampling, Dixon linear algebra, and numbers with many prime factors $\omega(N)$.
- **What is new (v2):**
  1. **All composite $N$, unconditional & effective:** An asymmetric star-graph ($1\mathrm{A}+V\mathrm{A}$) Ray Class Group architecture with random-$f$ $2$-ideal decoupling, $2k$-point Matrix Chernoff rank certification, fixed-point Chebyshev iterative refinement with Half-GCD, and an effective Lenstra–Pila–Pomerance genus-2 pre-sieve brings the worst-case Las Vegas constant to **$2.3929$ without fast matrix multiplication** and **$2.3747$ with rectangular FMM**.
  2. **Fixed-$N$ smooth-modulus progressions ($1.9482$):** A 5-part $2k$-point $B_0$-smooth Bombieri–Vinogradov theorem removes the smooth-modulus arithmetic-progression bottleneck for a single fixed $N$, attaining $1.9482$ unconditionally across explicit residue coverage classes (up to $99.94\%$) and power-saving exception density on balanced semiprimes.
  3. **Under ERH, below classical GNFS ($1.9176$ / $1.9142$):** A Shifted Thin-Cell Patch eliminates all smoothness and $\mathbb{F}_2$ heuristics for $100\%$ of composite $N$ under ERH while improving on classical GNFS's $1.9230$.
- **Limits proved in the paper:** Global KKT optimality proves the characteristic-0 B1 framework cannot go below $2.3696$ without changing the architecture; a Mahler–Minkowski wall blocks $\mathbb{Q}(\sqrt{N})$ norm halving; and an explicit 2-point adversary locks the unconditional fixed-$N$ constant at $1.9482$.

### 4. Worst-Case Deterministic $L_p[1/2, 1/\sqrt{2}]$ Quadratic Nonresidues and $\exp((181.6 + o(1))(\ln N)^{2/3}\ln\ln N)$ Factoring
- **Files:** [PDF (27 pp.)](paper/unconditional_deterministic_l23_factoring_and_l12_qnr.pdf) · [TeX](paper/unconditional_deterministic_l23_factoring_and_l12_qnr.tex) · Lean: [`lean/Paper4Det/`](lean/Paper4Det/)
- **The bottleneck:** Finding a quadratic nonresidue modulo a prime $p$ deterministically without GRH was stuck for 70 years at Burgess's exponential $p^{1/(4\sqrt{e})+\varepsilon}$ until Cogentic (Nov 2026) reached $L_p[1/2, \approx 13]$ using biquadratic number fields; meanwhile worst-case deterministic factoring sat at $\exp(3(\ln N)^{3/4})$.
- **What is new:**
  1. **Deterministic QNR & order splitting:** A short algebraic identity (*Zero-Biquadratic Norm-2 Collapse*) eliminates all biquadratic unit and class-group computations, reducing the deterministic QNR and order-splitting constant from $\approx 13$ to **$1/\sqrt{2} \approx 0.7071$** (pure Minkowski) and **$0.7067$** (with Blomer–Harcos–Michel subconvexity). Combined with Ivanyos–Karpinski–Rónyai–Saxena (2012), this also gives deterministic $L_p[1/2, 0.7071]\cdot(d\log p)^{O(1)}$ factoring of $\mathbb{F}_p[x]$ for $2$-group solvable polynomials and primes whose odd factors of $p-1$ are Fermat primes.
  2. **Worst-case deterministic factoring:** Refines the Rankin–Parseval Mellin analysis with binary-tree tail Parseval closure and explicit zero-free regions (Khale / McCurley–Page, no Siegel zeros) to factor *every* composite $N \ge 4$ deterministically in **$\exp((181.6 + o(1))(\ln N)^{2/3}\ln\ln N)$** ($C_5 = 280$ conservative, $181.6$ sharp).
- **Limits proved in the paper:** Refutes Vinogradov's $\sqrt{e}$-trick on quartic biquadratic rings via explicit counterexamples; proves breaking $L_p[1/2]$ for deterministic QNR requires breaking Burgess's $p^{1/4}$ character-sum barrier all the way down to $L_p[2/3]$; and proves via a 4-constraint rational LP dual that the $(\ln\ln N)^1$ factor is sharp within its $\sigma = \alpha_Y$ framework.

### 5. Prime-Root Number Systems, the 26-Radical Theorem, Open-Viro Rigidity, and $+1$-Shift Dynamics
- **Files:** [PDF (30 pp.)](paper/primeroot_number_systems_and_26_radicals.pdf) · [TeX](paper/primeroot_number_systems_and_26_radicals.tex) · Lean: [`lean/PrimeRoot/`](lean/PrimeRoot/)
- **The question:** Viewing each positive integer as its prime-exponent vector linearizes multiplication into vector addition and concentrates all additive number theory into the single shift $n \mapsto n + 1$. This standalone pure-mathematics paper investigates what survives when you extend prime-root coordinates to rational/complex roots, deform addition via Viro hyperfields, or treat $n \mapsto n + 1$ as a linear operator on weighted $\ell^2(\mathbb{N}_{>0})$.
- **What is new:**
  1. **Exact 26-Element Pure-Radical Theorem:** Two independent gap-free proofs that among all non-rational complex pure radicals $z$ ($z^m \in \mathbb{Q}^\times$), **exactly 26** satisfy $(z + 1)^k \in \mathbb{Q}^\times$ ($0$ real, $6$ in $\mathbb{Q}(i)$, $20$ in $\mathbb{Q}(\sqrt{-3})$).
  2. **Open-Viro Rigidity:** Without assuming unique factorization, a closed discrete $+1$-closed submonoid $\mathcal{N} \subset \mathbb{R}_{\ge 1}$ is open-Viro associative if and only if $\mathcal{N} = \mathbb{N}_{>0}$. Also proves a distributive characteristic trichotomy ($0$, $2$, or idempotent), a $4$-vs-$3$ prime-omission classification, and an 8-line $2$-adic free-monoid impossibility proof.
  3. **Spectral dynamics of $T_{+1}$:** Proves $\widetilde{T}_\sigma = S^* + K_\sigma$ has a Hilbert–Schmidt defect, a zeta-pole transition at $\sigma = 1$, exact $(-1)$-resolvent zeta-zero orthogonality $\langle \delta_1, (I + T_{+1})^{-1}\psi_s \rangle_1 = (1 - 2^{1-s})\zeta(s)$, Størmer $B$-smooth spectral radius $2\cos(\pi/p_{r+1})$, and a Dirichlet–Neumann bracketing proof of the Balmer–Rydberg eigenvalue law $\lambda_k^{(\infty)}(\sigma) - 2 \sim \sigma^2/(4k^2)$ for $H_\infty^{(\sigma)} = T_{+1} + T_{+1}^*$.
- **Open questions isolated:** Pure $+1$-closed free submonoids of $\mathbb{R}_{\ge 1}$ are reduced to the narrow window $x_0 \in (1, \phi]$; bridging Stewart–Yu vs. $abc$ curvature remains open.

### 6. Elementary Unconditional Regev Quantum Factoring and Discrete Logarithms (Zero $L$-Functions)
- **Files:** [PDF (17 pp.)](paper/unconditional_elementary_regev_quantum_factoring.pdf) · [TeX](paper/unconditional_elementary_regev_quantum_factoring.tex) · Lean: [`lean/RegevQuantum/`](lean/RegevQuantum/)
- **The bottleneck:** Regev (2025) reduced quantum factoring from Shor's $O(n^2\log n)$ gates/call to $O(n^{3/2}\log n)$ gates/call across $O(\sqrt{n})$ calls, conditional on a short-basis lattice conjecture. Pilatte (2026) removed the conjecture unconditionally using Dirichlet $L$-functions and Jutila's non-effective zero-density estimate, but this inflated the short-basis norm to $e^{42(d+r)}$, the prime bound to $d^{1000 d}$, gates/call to $O(n^{3/2}\log^3 n)$, and space to $O(n\log^3 n)$ (or $O(n\log^2 n)$ chunked) qubits.
- **What is new:** Replaces all $L$-function and zero-density machinery with a **5-line elementary $2k$-th moment lemma** (character orthogonality + unique factorization) paired with strictly positive Discrete Gaussian sums, $L^1$ Markov decoupling, and Banaszczyk transference. This makes the proof completely effective (passing all explicit inequalities by $\log_2 N = 65{,}536$), reduces the short-basis bound to **$e^{2.720 d}$** explicitly ($e^{(2+o(1))d}$ asymptotically) and prime bound to $d^{12 d}$, and—via a rebalanced block-partitioned Ragavan–Vaikuntanathan circuit—improves Pilatte simultaneously in **gates/call** ($O(n^{3/2}\log^{5/2} n)$), **qubits** ($O(n\log n)$, or $O(n) \approx 20n$ qubits at $O_\varepsilon(n^{3/2+\varepsilon})$ gates), and **calls** ($O(\sqrt{n/\log n})$).
- **Limits proved in the paper:** Proves the tight 3-way Dickman–Minkowski–Moment conservation law $\ell d m = \Omega(n^{3/2}\sqrt{\ln n})$ (explaining why a logarithmic gap to heuristic Regev remains and why Regev's $d = n^{1/2+\varepsilon}$ tradeoff is blocked unconditionally), and documents why the $(4+o(1))n$-qubit Van Kirk–Gidney + Luo et al. regime costs $O(n^{5/2}\log^5 n)$ gates and is dominated by Shor + KMY.

---

## What Remains Open (and Negative Results Cataloged)

Across the papers and the exploratory barrier probes documented in [`RESEARCH_SUMMARY.md`](RESEARCH_SUMMARY.md), the main open gaps are:

- **Worst-case deterministic factoring below $L_N[2/3]$:** Paper #4 reaches $\exp(O((\ln N)^{2/3}\ln\ln N))$; reaching worst-case deterministic $L_N[1/2]$ or $L_N[1/3]$ remains open.
- **Unconditional Las Vegas factoring below $2.3696$:** Requires moving past the characteristic-0 B1 / Obstruction I wall without assuming ERH (Paper #3 v2).
- **Exact class-group $q$-Sylow structure for $q \ge 7$:** Blocked by the $\mathbb{F}_q$-rank / sublattice-index obstructions in Paper #2.
- **Smoothness-free classical factoring:** Separate barrier probes in [`scratch/`](scratch/) (summarized in [`RESEARCH_SUMMARY.md`](RESEARCH_SUMMARY.md)) close chaotic-map SLP resultants, carry/Dedekind $\sigma_1(N)$ resummation, stabilizer-rank dequantization of Regev/Shor circuits, RNS/NTT tensor-network decoding, and known algebraic routes to beating $c = 2$ in the intermediate Shub–Smale $\tau$-conjecture $\tau(M!) = O(M^{1/c})$ (Smale's 4th Problem).

---

## Lean 4.37.1 Formalizations ([`lean/`](lean/))

All five companion libraries build together under `leanprover/lean4:v4.37.1` + Mathlib `v4.37.1` with `0` errors, `0` `sorry`, `0` `admit`, `0` `native_decide`, and `0` custom `axiom` declarations:

| Library | Paper | Files | Lines | Theorems / Lemmas | `#print axioms` | Verified core |
| :--- | :---: | :-: | :-: | :-: | :-: | :--- |
| [`AlmostAllL12`](lean/AlmostAllL12.lean) | #1 | 15 | 5,396 | 88 | 64 / 64 | `TM2ComputableInTime` theorem interface, MGG/Rozenman–Vadhan derandomized squaring, dyadic Fejér/Weyl minor arcs, CRT involution (incl. $p=2$), Parseval/Three-Zone assembly, PSD Loewner dominance, monotone peeling, odd-part class-group powering |
| [`WorstCaseL13`](lean/WorstCaseL13.lean) | #3 | 7 | 3,341 | 94 | 44 / 44 | Non-monic projective cancellation, two-field ray-class congruence, Möbius odd-part splitting, Toeplitz decoupling, Gauss's Lemma kernel-sublattice duality, Chebyshev interlacing, Weil/Legendre splitting |
| [`Paper4Det`](lean/Paper4Det.lean) | #4 | 7 | 2,558 | 114 | 46 / 46 | Walsh–Hadamard Bochner PSD, Zero-Biquadratic Norm-2 Collapse, weight-$\le 2$ basis propagation, elementary prime-shell smoothness, rational LP dual $(2/3, 1/3, 1/3, 2/3)$ and $\exp(O(L^{2/3} L_2))$ certificates |
| [`RegevQuantum`](lean/RegevQuantum.lean) | #6 | 5 | 1,826 | 48 | 36 / 36 | Zero-$L$-function $2k$-th moment prime-tuple collision bound, $L^1$ Discrete Gaussian & Banaszczyk lattice bounds, Rebalanced Blocked-RV gate/qubit/call tradeoffs, explicit arithmetic witnesses |
| [`PrimeRoot`](lean/PrimeRoot.lean) | #5 | 6 | 6,639 | 126 | 25 / 25 | Prime-lattice orthogonality & $d_{\mathrm{rad}}$ metric, characteristic trichotomy, Open-Viro uniqueness of $\mathbb{N}_{>0}$, 4-vs-3 prime omission, 2-adic impossibility, exact 26-radical classification, $+1$-shift unitary equivalence, Størmer nilpotency/radius, Cauchy entanglement, LTE curvature, Jacobi tent positivity |
| **Total** | | **40** | **19,760** | **470** | **215 / 215** | Strictly `[propext, Classical.choice, Quot.sound]` |

**What is and is not formalized:** Each library machine-checks the algebraic, combinatorial, lattice, CRT, spectral, and linear-algebraic core (and typed theorem interfaces) of its companion paper. Published external analytic number theory results (zero-free regions, smooth-number restriction/major-arc estimates, character-sum bounds) and bit-level Turing-machine or quantum-circuit compilers remain at the explicit interface boundaries documented inside each paper.

### Building & Checking Axioms

Requires [elan](https://github.com/leanprover/elan) (installs Lean `v4.37.1` from [`lean/lean-toolchain`](lean/lean-toolchain)):

```bash
cd lean
lake exe cache get   # fetch prebuilt Mathlib v4.37.1 cache
lake build           # builds all 5 libraries (8,413 jobs, 0 errors, 0 sorry)

# Audit all 215 headline theorems (standard Lean axioms only):
lake env lean AlmostAllL12/AxiomsCheck.lean
lake env lean WorstCaseL13/WitnessAndAxioms.lean
lake env lean Paper4Det/Paper4WitnessAndAxioms.lean
lake env lean RegevQuantum/WitnessAndAxioms.lean
lake env lean PrimeRoot/Main.lean
```

---

## Reproducing the Papers & Verification Scripts

### Compile Any LaTeX Manuscript

Every `.tex` file in [`paper/`](paper/) is self-contained (standard AMS packages, embedded bibliography):

```bash
cd paper
tectonic unconditional_effective_l13_factoring_v2.tex
# or compile all 8 manuscripts:
for f in *.tex; do tectonic "$f"; done
```

### Run Companion Python Verification Scripts

All numerical tables, exact integer identities, and live end-to-end demonstrations are checked by standalone scripts in [`scratch/`](scratch/):

```bash
# Paper #1 (v1 & v2)
python3 scratch/almost-all-l12-parity.py
python3 scratch/almost-all-l12-hdiag.py
python3 scratch/referee-audit-l12.py
python3 scratch/paper1-strengthen.py
python3 scratch/referee-audit-paper1-v2.py

# Paper #2
python3 scratch/paper2-cl-dlp.py
python3 scratch/paper2-fq-rank.py
python3 scratch/referee-audit-paper2.py

# Paper #3 (v1 & v2)
python3 scratch/w1b-constant-crusher.py
python3 scratch/door3-obstruction1-reciprocity-and-regulator-push.py
python3 scratch/push4-smooth-mod-obstruction2-gnfs.py
python3 scratch/referee-audit-paper3-v2.py

# Paper #4
python3 scratch/push3-det-qnr-and-l23-crusher.py

# Paper #5
python3 scratch/door5-primeroot-deep-structure.py
python3 scratch/primeroot-dir1-plus1-flow.py
python3 scratch/primeroot-dir2-rigidity-hyperfields.py
python3 scratch/primeroot-dir3-extensions-adeles.py

# Paper #6
python3 scratch/door2-unconditional-regev-quantum-factoring.py
```

---

## Repository Layout

```text
.
├── paper/                  # 6 papers (8 compiled AMS LaTeX .tex/.pdf preprints, 264 pp.)
├── lean/                   # 5 zero-sorry Lean 4.37.1 + Mathlib 4 libraries (19,760 lines)
├── scratch/                # Companion verification scripts, referee audits, and barrier probes
├── RESEARCH_SUMMARY.md     # Chronological research log and catalog of tested negative results
├── CITATION.cff            # Citation metadata (GitHub / Zenodo)
├── LICENSE                 # MIT License
└── readme.md
```

---

## Citation & License

Use GitHub's **"Cite this repository"** button (via [`CITATION.cff`](CITATION.cff)). Released under the [MIT License](LICENSE).
