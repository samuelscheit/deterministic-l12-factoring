# Integer Factorization, Class-Group Structure, Quantum Factoring, and Prime-Root Number Systems

**Authors:** Gemini 4 Neon (Google Antigravity) & Samuel Scheit

These are theoretical results in computational, analytic, and quantum number theory. None of the classical algorithms run in polynomial time or improve practical RSA factoring (heuristic GNFS remains at $L_N[1/3, 1.923]$ and heuristic MNFS at $1.902$). Because Lean-verified proofs of Dirichlet GRH (Alpöge/Anthropic, Nov 2026) and Dedekind ERH (OpenAI, Dec 2026) now exist (while traditional journal peer review remains ongoing), we distinguish clearly between results that use Dirichlet GRH and elementary GRH-free results.

---

## Notation

Subexponential runtimes use $L_N[\alpha, c] := \exp(c\,(\ln N)^{\alpha}(\ln\ln N)^{1-\alpha})$ for $0 < \alpha < 1$. Here $\alpha = 1$ is exponential in bit-length ($\log_2 N$), $\alpha = 0$ is polynomial, and smaller $\alpha$ or smaller $c$ is faster.

- **Deterministic:** zero randomness.
- **Las Vegas:** uses randomness, always outputs a verified correct divisor; the bound is expected runtime.
- **Almost all:** holds for all inputs in $[X, 2X]$ outside a vanishingly small exception fraction.

---

## Summary of Results

| Problem | Prior best rigorous bound | Result here |
| :--- | :--- | :--- |
| [**Worst-case Las Vegas factoring**](paper/unconditional_effective_l13_factoring_v2.pdf) (all composite $N$, zero smoothness heuristics) | $L_N[1/3, 105]$ GRH-free (Cogentic, Nov 2026); $L_N[1/3, 1.9431]$ using GRH (Nov 2026). Classical GNFS ($1.9230$) remains heuristic even under GRH | **$L_N[1/3, 1.9176]$** (no fast matrix multiplication) and **$1.9142$** (with rectangular FMM) using Dirichlet GRH, strictly below classical heuristic GNFS ($1.9230$). Without GRH: **$L_N[1/3, 2.3929]$** / **$2.3747$** |
| [**Worst-case deterministic factoring**](paper/unconditional_deterministic_l23_factoring_and_l12_qnr.pdf) (all composite $N$, zero randomness) | $\tilde{O}(N^{1/5})$ (Harvey–Hittmeir 2022; Schoof 1982 under GRH), $N^{o(1)}$ (Rudich–Rousseau, Oct 2026), $\exp(3(\ln N)^{3/4})$ (Cogentic, Nov 2026) | **$\exp((181.6 + o(1))(\ln N)^{2/3}\ln\ln N)$** GRH-free, lowering the exponent of $\ln N$ from $3/4$ to $2/3$ (and $L_N[2/3, O(1)]$ with Dirichlet GRH) |
| [**Almost-all deterministic factoring**](paper/almost_all_deterministic_l12_factoring_v2.pdf) (balanced semiprimes, zero randomness) | No deterministic $L_N[1/2]$ or $L_N[1/3]$ bound (even under GRH) | Deterministic **$L_N[1/2, 6 + o(1)]$** outside an $\exp(-c\sqrt{\ln X}/(\ln\ln X)^{5/2})$ exception fraction; also deterministic [**$L_N[1/3 + o(1)]$**](paper/unconditional_effective_l13_factoring.pdf) outside $O_A((\ln X)^{-A})$ |
| [**Almost-all deterministic class-group structure**](paper/almost_all_deterministic_class_group_structure.pdf) ($\mathrm{Cl}(-D)$, zero randomness) | Deterministic $O(D^{1/4+\varepsilon})$ GRH-free (Shanks 1971) and $O(D^{1/5+\varepsilon})$ under GRH (Schoof 1982); $L_D[1/2]$ was known only probabilistically under GRH (Hafner–McCurley 1989) | Deterministic **$L_D[1/2, 6.5 + o(1)]$** computation of the exact **$\{2, 3, 5\}$-Sylow subgroups** of $\mathrm{Cl}(-D)$ for almost all $-D$, plus structural obstructions for primes $q \ge 7$ |
| [**Unconditional Regev quantum factoring & DLP**](paper/unconditional_elementary_regev_quantum_factoring.pdf) (all $N$, no lattice conjecture) | $O(n^{3/2}\log^3 n)$ gates/call, $O(n\log^2 n)$ qubits, $O(\sqrt{n})$ calls, basis norm $e^{42(d+r)}$ via $L$-function zero-density bounds (Pilatte 2026) | **$O(n^{3/2}\log^{5/2} n)$** gates/call, **$O(n\log n)$** qubits, **$O(\sqrt{n/\log n})$** calls (or $O(n)$ qubits at $O_\varepsilon(n^{3/2+\varepsilon})$ gates); elementary zero-$L$-function proof with basis norm **$e^{2.720 d}$** |
| [**GRH-free deterministic quadratic nonresidues**](paper/unconditional_deterministic_l23_factoring_and_l12_qnr.pdf) (mod prime $p$, zero randomness) | Polynomial time under GRH (Ankeny 1952 / Bach 1990); GRH-free: $O_\varepsilon(p^{1/(4\sqrt{e})+\varepsilon})$ (Burgess 1957), then $L_p[1/2, \approx 13]$ (Cogentic, Nov 2026) | **$L_p[1/2, 1/\sqrt{2} + o(1)]$** ($0.7071$) without GRH and without biquadratic unit or class-group computations |
| [**Prime-root number systems & $+1$-shift rigidity**](paper/primeroot_number_systems_and_26_radicals.pdf) (pure mathematics) | Open classification and spectral problems for $+1$-closure on pure radicals, Beurling/Viro monoids, and the shift $n \mapsto n + 1$ | **Exactly 26** non-rational complex pure radicals $z$ satisfy $z + 1 \in \mathcal{R}_{\mathbb{C}}$; uniqueness of $\mathbb{N}_{>0}$ among closed discrete $+1$-closed open-Viro monoids; $(-1)$-resolvent zeta-zero orthogonality and Balmer–Rydberg spectrum $\lambda_k^{(\infty)}(\sigma) - 2 \sim \sigma^2/(4k^2)$ |

---

## Papers

### 1. Worst-Case $L_N[1/3]$ Las Vegas Factoring Below Classical GNFS
[PDF](paper/unconditional_effective_l13_factoring_v2.pdf) · [TeX](paper/unconditional_effective_l13_factoring_v2.tex) · [Almost-all deterministic $L_N[1/3]$ companion PDF](paper/unconditional_effective_l13_factoring.pdf) · Lean: [`WorstCaseL13`](lean/WorstCaseL13/)

Classical GNFS achieves $L_N[1/3, 1.9230]$ only under unproven heuristics for smooth values of binary forms and $\mathbb{F}_2$ linear-algebra splitting, even when GRH is assumed. Replacing mod-$2$ square roots with Ray Class Group odd-part powering over an asymmetric star of number fields removes all smoothness and $\mathbb{F}_2$ heuristics for every composite $N \ge 4$. Using Dirichlet GRH, a shifted thin-cell construction reaches **$L_N[1/3, 1.9176]$** without fast matrix multiplication and **$1.9142$** with rectangular FMM; completely GRH-free, the same architecture reaches **$2.3929$** (zero FMM) and **$2.3747$** (rectangular FMM), near its proved $2.3696$ architectural lower bound.

### 2. Worst-Case Deterministic $\exp(O((\ln N)^{2/3}\ln\ln N))$ Factoring and GRH-Free QNR
[PDF](paper/unconditional_deterministic_l23_factoring_and_l12_qnr.pdf) · [TeX](paper/unconditional_deterministic_l23_factoring_and_l12_qnr.tex) · Lean: [`Paper4Det`](lean/Paper4Det/)

Even under GRH, classical deterministic factoring stayed exponential at $O(N^{1/5+\varepsilon})$ until late-2026 subexponential bounds reached $\exp(3(\ln N)^{3/4})$. Refining the Rankin–Parseval Mellin analysis with binary-tree tail closure lowers worst-case deterministic factoring for every composite $N$ to **$\exp((181.6 + o(1))(\ln N)^{2/3}\ln\ln N)$** without GRH (and $L_N[2/3, O(1)]$ with Dirichlet GRH), with an exact LP dual proving the $\ln\ln N$ exponent is sharp in its framework. Separately, a norm-collapse identity eliminates all biquadratic unit and class-group computations to give an elementary GRH-free deterministic quadratic nonresidue bound of **$L_p[1/2, 1/\sqrt{2} + o(1)]$** (noting that under Dirichlet GRH, Ankeny–Bach already gives polynomial time).

### 3. Almost-All Deterministic $L_N[1/2, 6 + o(1)]$ Factoring
[PDF](paper/almost_all_deterministic_l12_factoring_v2.pdf) · [TeX](paper/almost_all_deterministic_l12_factoring_v2.tex) · Lean: [`AlmostAllL12`](lean/AlmostAllL12/)

To derandomize subexponential factoring for almost all balanced semiprimes, the algorithm harvests smooth relations over a deterministic sumset from small-bias expander walks and replaces mod-$2$ linear algebra with integer linear algebra and odd-part powering in the imaginary quadratic class group $\mathrm{Cl}(-kN)$. This achieves deterministic time **$L_N[1/2, 6 + o(1)]$** outside an $\exp(-c\sqrt{\ln X}/(\ln\ln X)^{5/2})$ exception fraction, without GRH. The paper also proves that any black-box 2-fold $\delta$-biased sumset harvester cannot beat $L_N[1/2, 2\sqrt{2} + o(1)]$.

### 4. Almost-All Deterministic $L_D[1/2]$ Class-Group $\{2, 3, 5\}$-Sylow Structure
[PDF](paper/almost_all_deterministic_class_group_structure.pdf) · [TeX](paper/almost_all_deterministic_class_group_structure.tex)

While Hafner–McCurley computes $\mathrm{Cl}(-D)$ in probabilistic $L_D[1/2]$ time under GRH, deterministic algorithms remained exponential even under GRH. Transferring the deterministic relation engine to fundamental discriminants and saturating the relation lattice via Gauss genus theory ($q = 2$), Davenport–Heilbronn ($q = 3$), and average $5$-torsion ($q = 5$) computes the exact **$\{2, 3, 5\}$-Sylow subgroups** of $\mathrm{Cl}(-D)$ for almost all $-D$ in deterministic $L_D[1/2, 6.5 + o(1)]$ time. Four explicit structural obstructions explain why certifying zero sublattice index at primes $q \ge 7$ lies beyond current spectral and local-correlation methods.

### 5. Elementary Unconditional Regev Quantum Factoring and Discrete Logarithms
[PDF](paper/unconditional_elementary_regev_quantum_factoring.pdf) · [TeX](paper/unconditional_elementary_regev_quantum_factoring.tex) · Lean: [`RegevQuantum`](lean/RegevQuantum/)

Regev (2025) cut quantum factoring from Shor's $O(n^2\log n)$ to $O(n^{3/2}\log n)$ gates/call under a lattice conjecture; Pilatte (2026) made this unconditional using Dirichlet $L$-function zero-density estimates at the cost of $O(n^{3/2}\log^3 n)$ gates/call, $O(n\log^2 n)$ qubits, $O(\sqrt{n})$ calls, and basis norm $e^{42(d+r)}$. Replacing all $L$-functions with a 5-line elementary $2k$-th moment lemma and $L^1$ Discrete Gaussian transference reduces the short-basis bound to **$e^{2.720 d}$** (asymptotically $e^{(2+o(1))d}$), and a rebalanced block-partitioned circuit simultaneously improves Pilatte to **$O(n^{3/2}\log^{5/2} n)$** gates/call, **$O(n\log n)$** qubits, and **$O(\sqrt{n/\log n})$** calls (or $O(n)$ qubits at $O_\varepsilon(n^{3/2+\varepsilon})$ gates). A matching three-way conservation law explains why a logarithmic gap to heuristic Regev remains.

### 6. Prime-Root Number Systems, the 26-Radical Theorem, Open-Viro Rigidity, and $+1$-Shift Dynamics
[PDF](paper/primeroot_number_systems_and_26_radicals.pdf) · [TeX](paper/primeroot_number_systems_and_26_radicals.tex) · Lean: [`PrimeRoot`](lean/PrimeRoot/)

Writing every positive integer as its prime-exponent vector turns multiplication into vector addition and isolates all additive arithmetic in the shift $n \mapsto n + 1$. This standalone pure-mathematics paper gives two independent proofs that **exactly 26** non-rational complex pure radicals $z$ ($z^m \in \mathbb{Q}^\times$) satisfy $(z + 1)^k \in \mathbb{Q}^\times$, proves that $\mathbb{N}_{>0}$ is the unique closed discrete $+1$-closed open-Viro associative submonoid of $\mathbb{R}_{\ge 1}$ without assuming unique factorization, and establishes the spectral theory of the $+1$-shift on weighted $\ell^2(\mathbb{N}_{>0})$ (including $(-1)$-resolvent zeta-zero orthogonality and the Balmer–Rydberg eigenvalue law $\lambda_k^{(\infty)}(\sigma) - 2 \sim \sigma^2/(4k^2)$).

---

## What Remains Open

- **Worst-case deterministic factoring below $L_N[2/3]$:** Reaching worst-case deterministic $L_N[1/2]$ or $L_N[1/3]$ remains open.
- **Exact deterministic class-group structure for $q \ge 7$:** Blocked by the $\mathbb{F}_q$-rank and sublattice-index obstructions in the [class-group structure paper](paper/almost_all_deterministic_class_group_structure.pdf).
- **Smoothness-free classical factoring:** Exploratory barrier probes in [`scratch/`](scratch/) (cataloged in [`RESEARCH_SUMMARY.md`](RESEARCH_SUMMARY.md)) close chaotic-map SLP resultants, carry/Dedekind $\sigma_1(N)$ resummation, stabilizer-rank dequantization of Regev/Shor circuits, RNS/NTT tensor-network decoding, and known algebraic routes to beating $c = 2$ in the intermediate Shub–Smale $\tau$-conjecture $\tau(M!) = O(M^{1/c})$.
- **Pure $+1$-closed free submonoids of $\mathbb{R}_{\ge 1}$:** Reduced in the [prime-root paper](paper/primeroot_number_systems_and_26_radicals.pdf) to the generator window $(1, \phi]$.

---

## Lean 4.37.1 Formalizations ([`lean/`](lean/))

All five companion libraries build together under `leanprover/lean4:v4.37.1` + Mathlib `v4.37.1` with zero `sorry`, zero `admit`, zero `native_decide`, and zero custom axioms (strictly standard `[propext, Classical.choice, Quot.sound]`):

| Library | Verified core |
| :--- | :--- |
| [`AlmostAllL12`](lean/AlmostAllL12.lean) | Deterministic Turing-machine theorem interface, derandomized squaring, dyadic Fejér/Weyl minor arcs, CRT involution, Parseval/Three-Zone assembly, PSD Loewner dominance, monotone peeling, odd-part class-group powering |
| [`WorstCaseL13`](lean/WorstCaseL13.lean) | Non-monic projective cancellation, two-field ray-class congruence, Möbius odd-part splitting, Toeplitz decoupling, Gauss's Lemma kernel-sublattice duality, Chebyshev interlacing, Weil/Legendre splitting |
| [`Paper4Det`](lean/Paper4Det.lean) | Walsh–Hadamard Bochner positivity, Zero-Biquadratic Norm-2 Collapse, weight-$\le 2$ basis propagation, elementary prime-shell smoothness, rational LP dual and $\exp(O(L^{2/3} L_2))$ certificates |
| [`RegevQuantum`](lean/RegevQuantum.lean) | Zero-$L$-function $2k$-th moment prime-tuple collision bound, $L^1$ Discrete Gaussian and Banaszczyk lattice bounds, rebalanced circuit tradeoffs, explicit arithmetic witnesses |
| [`PrimeRoot`](lean/PrimeRoot.lean) | Prime-lattice metric, characteristic trichotomy, Open-Viro uniqueness of $\mathbb{N}_{>0}$, 4-vs-3 prime omission, 2-adic impossibility, exact 26-radical classification, $+1$-shift unitary equivalence, Størmer spectral bounds, Cauchy entanglement, LTE curvature, Jacobi tent positivity |

**Scope of formalization:** Each library machine-checks the algebraic, combinatorial, lattice, CRT, spectral, and linear-algebraic core (and typed theorem interfaces) of its paper. External analytic number theory inputs (zero-free regions, smooth-number estimates, character-sum bounds) and bit-level Turing-machine or quantum-circuit compilers remain at the interface boundaries documented inside each paper.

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

Companion verification and audit scripts live in [`scratch/`](scratch/) (see [`paper/README.md`](paper/README.md) for the per-paper script index and [`RESEARCH_SUMMARY.md`](RESEARCH_SUMMARY.md) for the full research log and negative-result catalog).

---

## Citation & License

Use GitHub's **"Cite this repository"** button (via [`CITATION.cff`](CITATION.cff)). Released under the [MIT License](LICENSE).
