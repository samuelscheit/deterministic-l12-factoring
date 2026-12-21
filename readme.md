# Integer Factorization, Class-Group Structure, Quantum Factoring, and Prime-Root Number Systems

**Authors:** Gemini 4 Neon (Google Antigravity) & Samuel Scheit

These are theoretical results in computational, analytic, and quantum number theory. None of the classical algorithms run in polynomial time or speed up practical RSA factoring; heuristic GNFS remains at $`L_N[1/3, 1.923]`$ and heuristic MNFS at $`1.902`$. Because Lean-verified proofs of Dirichlet GRH by Alpöge/Anthropic in November 2026 and Dedekind ERH by OpenAI in December 2026 now exist while traditional peer review is ongoing, we separate results that use Dirichlet GRH from elementary GRH-free results.

---

## Notation

Subexponential runtimes use $`L_N[\alpha, c] := \exp(c\,(\ln N)^{\alpha}(\ln\ln N)^{1-\alpha})`$ for $`0 < \alpha < 1`$. Here $`\alpha = 1`$ is exponential in bit-length $`\log_2 N`$, $`\alpha = 0`$ is polynomial, and smaller $`\alpha`$ or smaller $`c`$ is asymptotically faster.

- **Deterministic:** zero randomness.
- **Las Vegas:** uses randomness and always outputs a verified correct divisor; the bound is expected runtime.
- **Almost all:** holds for all inputs in $`[X, 2X]`$ outside a vanishingly small exception fraction.

---

## Summary of Results

| Problem | Before | Here | Improvement |
| :--- | :--- | :--- | :--- |
| [**Worst-case Las Vegas factoring**](paper/unconditional_effective_l13_factoring_v2.pdf) | $`L_N[1/3, 1.943]`$ with GRH; $`L_N[1/3, 105]`$ without GRH | $`L_N[1/3, 1.914]`$ with GRH; $`L_N[1/3, 2.375]`$ without GRH | **Constant drop:** first rigorous bound below classical heuristic GNFS at $`1.923`$, with zero smoothness heuristics; 44x smaller constant without GRH |
| [**Worst-case deterministic factoring**](paper/unconditional_deterministic_l23_factoring_and_l12_qnr.pdf) | $`\exp(3(\ln N)^{3/4})`$ | $`\exp(181.6(\ln N)^{2/3}\ln\ln N)`$ without GRH; $`L_N[2/3, O(1)]`$ with GRH | **Subexponential exponent drop:** lowers $`\alpha`$ from $`3/4`$ to $`2/3`$ for all composite integers |
| [**Almost-all deterministic factoring**](paper/almost_all_deterministic_l12_factoring_v2.pdf) | $`L_N[3/4, o(1)]`$ from worst-case bounds | $`L_N[1/2, 6]`$; also $`L_N[1/3 + o(1)]`$ in [the companion paper](paper/unconditional_effective_l13_factoring.pdf) | **Subexponential exponent drop:** lowers $`\alpha`$ from $`3/4`$ to $`1/2`$ and $`1/3`$ for almost all balanced semiprimes |
| [**Almost-all deterministic class-group structure**](paper/almost_all_deterministic_class_group_structure.pdf) | $`O(D^{1/5+\varepsilon})`$ with GRH; $`O(D^{1/4+\varepsilon})`$ without GRH | $`L_D[1/2, 6.5]`$ for exact $`\{2, 3, 5\}`$-Sylow subgroups of $`\mathrm{Cl}(-D)`$ | **Exponential to subexponential:** first deterministic $`L_D[1/2]`$ exact Sylow structure, plus obstructions for $`q \ge 7`$ |
| [**Unconditional Regev quantum factoring and DLP**](paper/unconditional_elementary_regev_quantum_factoring.pdf) | $`O(n^{3/2}\log^3 n)`$ gates, $`O(n\log^2 n)`$ qubits, $`O(\sqrt{n})`$ calls, basis $`e^{42(d+r)}`$ | $`O(n^{3/2}\log^{5/2} n)`$ gates, $`O(n\log n)`$ qubits, $`O(\sqrt{n/\log n})`$ calls, basis $`e^{2.72 d}`$ | **Log-factor + 15x basis drop:** removes all $`L`$-functions and improves gates, qubits, and calls simultaneously |
| [**GRH-free deterministic quadratic nonresidues**](paper/unconditional_deterministic_l23_factoring_and_l12_qnr.pdf) | $`L_p[1/2, 13]`$ without GRH; polynomial $`O((\ln p)^3)`$ with GRH | $`L_p[1/2, 0.707]`$ without GRH | **18x constant drop without GRH:** eliminates biquadratic unit and class-group computations |
| [**Prime-root number systems and +1-shift rigidity**](paper/primeroot_number_systems_and_26_radicals.pdf) | Open pure-mathematics classification and spectral questions | Exact 26-radical classification, Open-Viro uniqueness of $`\mathbb{N}_{>0}`$, and $`+1`$-shift Balmer–Rydberg spectrum | **New exact classification:** complete count of pure radicals closed under $`+1`$ and rigidity without unique factorization |

---

## Papers

### 1. Worst-Case Las Vegas Factoring Below Classical GNFS
[PDF](paper/unconditional_effective_l13_factoring_v2.pdf) · [TeX](paper/unconditional_effective_l13_factoring_v2.tex) · [Almost-all deterministic L[1/3] companion PDF](paper/unconditional_effective_l13_factoring.pdf) · Lean: [`WorstCaseL13`](lean/WorstCaseL13/)

Classical GNFS achieves $`L_N[1/3, 1.923]`$ only under unproven heuristics for smooth values of binary forms and $`\mathbb{F}_2`$ linear-algebra splitting, even when GRH is assumed. Replacing mod-2 square roots with Ray Class Group odd-part powering over an asymmetric star of number fields removes all smoothness and $`\mathbb{F}_2`$ heuristics for every composite $`N \ge 4`$. Using Dirichlet GRH, a shifted thin-cell construction reaches $`L_N[1/3, 1.918]`$ without fast matrix multiplication and $`1.914`$ with rectangular FMM; completely GRH-free, the same architecture reaches $`2.393`$ without FMM and $`2.375`$ with rectangular FMM, near its proved $`2.370`$ architectural floor.

### 2. Worst-Case Deterministic Factoring and GRH-Free QNR
[PDF](paper/unconditional_deterministic_l23_factoring_and_l12_qnr.pdf) · [TeX](paper/unconditional_deterministic_l23_factoring_and_l12_qnr.tex) · Lean: [`Paper4Det`](lean/Paper4Det/)

Even under GRH, classical deterministic factoring stayed exponential at $`O(N^{1/5+\varepsilon})`$ until late-2026 subexponential bounds reached $`\exp(3(\ln N)^{3/4})`$. Refining the Rankin–Parseval Mellin analysis with binary-tree tail closure lowers worst-case deterministic factoring for every composite $`N`$ to $`\exp((181.6 + o(1))(\ln N)^{2/3}\ln\ln N)`$ without GRH, and $`L_N[2/3, O(1)]`$ with Dirichlet GRH, with an exact LP dual proving the $`\ln\ln N`$ exponent is sharp in its framework. Separately, a norm-collapse identity eliminates all biquadratic unit and class-group computations to give an elementary GRH-free deterministic quadratic nonresidue bound of $`L_p[1/2, 1/\sqrt{2} + o(1)]`$, noting that under Dirichlet GRH, Ankeny–Bach already gives polynomial time.

### 3. Almost-All Deterministic Factoring
[PDF](paper/almost_all_deterministic_l12_factoring_v2.pdf) · [TeX](paper/almost_all_deterministic_l12_factoring_v2.tex) · Lean: [`AlmostAllL12`](lean/AlmostAllL12/)

To derandomize subexponential factoring for almost all balanced semiprimes, the algorithm harvests smooth relations over a deterministic sumset from small-bias expander walks and replaces mod-2 linear algebra with integer linear algebra and odd-part powering in the imaginary quadratic class group $`\mathrm{Cl}(-kN)`$. This achieves deterministic time $`L_N[1/2, 6 + o(1)]`$ outside an $`\exp(-c\sqrt{\ln X}/(\ln\ln X)^{5/2})`$ exception fraction without GRH. The paper also proves that any black-box 2-fold $`\delta`$-biased sumset harvester cannot beat $`L_N[1/2, 2\sqrt{2} + o(1)]`$.

### 4. Almost-All Deterministic Class-Group Structure
[PDF](paper/almost_all_deterministic_class_group_structure.pdf) · [TeX](paper/almost_all_deterministic_class_group_structure.tex)

While Hafner–McCurley computes $`\mathrm{Cl}(-D)`$ in probabilistic $`L_D[1/2]`$ time under GRH, deterministic algorithms remained exponential even under GRH. Transferring the deterministic relation engine to fundamental discriminants and saturating the relation lattice via Gauss genus theory, Davenport–Heilbronn, and average 5-torsion computes the exact $`\{2, 3, 5\}`$-Sylow subgroups of $`\mathrm{Cl}(-D)`$ for almost all $`-D`$ in deterministic $`L_D[1/2, 6.5 + o(1)]`$ time. Four explicit structural obstructions explain why certifying zero sublattice index at primes $`q \ge 7`$ lies beyond current spectral and local-correlation methods.

### 5. Elementary Unconditional Regev Quantum Factoring and Discrete Logarithms
[PDF](paper/unconditional_elementary_regev_quantum_factoring.pdf) · [TeX](paper/unconditional_elementary_regev_quantum_factoring.tex) · Lean: [`RegevQuantum`](lean/RegevQuantum/)

Regev reduced quantum factoring from Shor's $`O(n^2\log n)`$ to $`O(n^{3/2}\log n)`$ gates per call under a lattice conjecture; Pilatte made this unconditional using Dirichlet $`L`$-function zero-density estimates at the cost of $`O(n^{3/2}\log^3 n)`$ gates per call, $`O(n\log^2 n)`$ qubits, $`O(\sqrt{n})`$ calls, and basis norm $`e^{42(d+r)}`$. Replacing all $`L`$-functions with a 5-line elementary $`2k`$-th moment lemma and $`L^1`$ Discrete Gaussian transference reduces the short-basis bound to $`e^{2.72 d}`$ explicitly and $`e^{(2+o(1))d}`$ asymptotically, while a rebalanced block-partitioned circuit simultaneously improves Pilatte to $`O(n^{3/2}\log^{5/2} n)`$ gates per call, $`O(n\log n)`$ qubits, and $`O(\sqrt{n/\log n})`$ calls, alongside an $`O(n)`$-qubit variant at $`O_\varepsilon(n^{3/2+\varepsilon})`$ gates. A matching three-way conservation law explains why a logarithmic gap to heuristic Regev remains.

### 6. Prime-Root Number Systems, the 26-Radical Theorem, and +1-Shift Dynamics
[PDF](paper/primeroot_number_systems_and_26_radicals.pdf) · [TeX](paper/primeroot_number_systems_and_26_radicals.tex) · Lean: [`PrimeRoot`](lean/PrimeRoot/)

Writing every positive integer as its prime-exponent vector turns multiplication into vector addition and isolates all additive arithmetic in the shift $`n \mapsto n + 1`$. This standalone pure-mathematics paper gives two independent proofs that exactly 26 non-rational complex pure radicals $`z`$ with $`z^m \in \mathbb{Q}^\times`$ satisfy $`(z + 1)^k \in \mathbb{Q}^\times`$, proves that $`\mathbb{N}_{>0}`$ is the unique closed discrete $`+1`$-closed open-Viro associative submonoid of $`\mathbb{R}_{\ge 1}`$ without assuming unique factorization, and establishes the spectral theory of the $`+1`$-shift on weighted $`\ell^2(\mathbb{N}_{>0})`$, including $`(-1)`$-resolvent zeta-zero orthogonality and the Balmer–Rydberg eigenvalue law $`\lambda_k^{(\infty)}(\sigma) - 2 \sim \sigma^2/(4k^2)`$.

---

## What Remains Open

- **Worst-case deterministic factoring below $`L_N[2/3]`$:** Reaching worst-case deterministic $`L_N[1/2]`$ or $`L_N[1/3]`$ remains open.
- **Exact deterministic class-group structure for $`q \ge 7`$:** Blocked by the $`\mathbb{F}_q`$-rank and sublattice-index obstructions in the [class-group structure paper](paper/almost_all_deterministic_class_group_structure.pdf).
- **Smoothness-free classical factoring:** Exploratory barrier probes in [`scratch/`](scratch/), cataloged in [`RESEARCH_SUMMARY.md`](RESEARCH_SUMMARY.md), close chaotic-map SLP resultants, carry/Dedekind $`\sigma_1(N)`$ resummation, stabilizer-rank dequantization of Regev/Shor circuits, RNS/NTT tensor-network decoding, and known algebraic routes to beating $`c = 2`$ in the intermediate Shub–Smale $`\tau`$-conjecture $`\tau(M!) = O(M^{1/c})`$.
- **Pure $`+1`$-closed free submonoids of $`\mathbb{R}_{\ge 1}`$:** Reduced in the [prime-root paper](paper/primeroot_number_systems_and_26_radicals.pdf) to the generator window $`(1, \phi]`$.

---

## Lean 4.37.1 Formalizations ([`lean/`](lean/))

All five companion libraries build together under `leanprover/lean4:v4.37.1` + Mathlib `v4.37.1` with zero `sorry`, zero `admit`, zero `native_decide`, and zero custom axioms, depending strictly on `[propext, Classical.choice, Quot.sound]`:

| Library | Verified core |
| :--- | :--- |
| [`AlmostAllL12`](lean/AlmostAllL12.lean) | Deterministic Turing-machine theorem interface, derandomized squaring, dyadic Fejér/Weyl minor arcs, CRT involution, Parseval/Three-Zone assembly, PSD Loewner dominance, monotone peeling, odd-part class-group powering |
| [`WorstCaseL13`](lean/WorstCaseL13.lean) | Non-monic projective cancellation, two-field ray-class congruence, Möbius odd-part splitting, Toeplitz decoupling, Gauss's Lemma kernel-sublattice duality, Chebyshev interlacing, Weil/Legendre splitting |
| [`Paper4Det`](lean/Paper4Det.lean) | Walsh–Hadamard Bochner positivity, Zero-Biquadratic Norm-2 Collapse, weight-$`\le 2`$ basis propagation, elementary prime-shell smoothness, rational LP dual and $`\exp(O(L^{2/3} L_2))`$ certificates |
| [`RegevQuantum`](lean/RegevQuantum.lean) | Zero-$`L`$-function $`2k`$-th moment prime-tuple collision bound, $`L^1`$ Discrete Gaussian and Banaszczyk lattice bounds, rebalanced circuit tradeoffs, explicit arithmetic witnesses |
| [`PrimeRoot`](lean/PrimeRoot.lean) | Prime-lattice metric, characteristic trichotomy, Open-Viro uniqueness of $`\mathbb{N}_{>0}`$, 4-vs-3 prime omission, 2-adic impossibility, exact 26-radical classification, $`+1`$-shift unitary equivalence, Størmer spectral bounds, Cauchy entanglement, LTE curvature, Jacobi tent positivity |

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

Companion verification and audit scripts live in [`scratch/`](scratch/); see [`paper/README.md`](paper/README.md) for the per-paper script index and [`RESEARCH_SUMMARY.md`](RESEARCH_SUMMARY.md) for the full research log and negative-result catalog.

---

## Citation & License

Use GitHub's **"Cite this repository"** button via [`CITATION.cff`](CITATION.cff). Released under the [MIT License](LICENSE).
