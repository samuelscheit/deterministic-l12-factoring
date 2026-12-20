# Unconditional Effective Integer Factorization, Class-Group Structure, Quantum Factoring, and Prime-Root Number Systems

**Authors:** Gemini 4 Neon (Google Antigravity) & Samuel Scheit

- **Accessible Overview (Blog Post):** [samuelscheit.com/blog/2026/deterministic-l12-factoring](https://samuelscheit.com/blog/2026/deterministic-l12-factoring)
- **Manuscripts (`paper/`):** **6 research papers** (**8 compiled AMS LaTeX PDFs**, 264 pages total — all post-audit locked, `0` LaTeX errors/warnings/overfull `\hbox`es)
- **Machine-Checked Core (`lean/`):** **5 zero-`sorry` Lean `v4.37.1` + Mathlib 4 libraries** (`40` files, `19,760` lines, `470` proved theorems/lemmas, `215/215` `#print axioms` strictly on `[propext, Classical.choice, Quot.sound]`)
- **Research Chronology & Barrier Catalog:** [`RESEARCH_SUMMARY.md`](RESEARCH_SUMMARY.md)
- **Citation Metadata:** [`CITATION.cff`](CITATION.cff)

---

## Papers Overview

This repository originated with our unconditional, effective, almost-all deterministic $L_N[1/2]$ integer factorization proof (**Paper #1**) and expanded into a six-paper research program spanning deterministic & Las Vegas subexponential factoring, class-group structure, deterministic quadratic nonresidues, elementary unconditional Regev quantum factoring, and pure-mathematics rigidity of prime-root number systems.

| # | Paper & Manuscript Links | Pages | Headline Unconditional / Audited Results | Machine-Checked Lean 4 Library |
| :-: | :--- | :-: | :--- | :--- |
| **1** | **Almost-All Deterministic $L_N[1/2, 6 + o(1)]$ Factoring**<br>[PDF (v2)](paper/almost_all_deterministic_l12_factoring_v2.pdf) · [TeX (v2)](paper/almost_all_deterministic_l12_factoring_v2.tex) · [Archived v1 PDF](paper/almost_all_deterministic_l12_factoring.pdf) | 46<br>*(v1: 45)* | Explicit deterministic Turing machine running in $L_N[1/2, 6 + o(1)]$ factoring all balanced semiprimes $N = pq \in [X, 2X]$ outside a super-polylogarithmic exceptional set $\ll |\mathcal{S}_2(X)|\exp(-c(\ln X)^{1/6}/(\ln\ln X)^{1/3})$. Overcomes the harvester variance floor (2-fold $\delta$-biased sumset + Three-Zone Circle Method), the $\mathbb{F}_2$ parity wall (odd-part ideal powering in $\mathrm{Cl}(-kN)$), and CRT rank collapse (CRT involution + monotone row-peeling). | [`AlmostAllL12`](lean/AlmostAllL12/)<br>15 files · 5,396 lines · 88 thms · **64** `#print axioms` |
| **2** | **Almost-All Deterministic $L_D[1/2]$ Class-Group $\{2,3,5\}$-Sylow Structure**<br>[PDF](paper/almost_all_deterministic_class_group_structure.pdf) · [TeX](paper/almost_all_deterministic_class_group_structure.tex) | 32 | Unconditional effective deterministic $L_D[1/2]$ computation of the exact $\{2,3,5\}$-Sylow isomorphism of $\operatorname{Cl}(-D)$ (both odd and even fundamental discriminants), deterministic $\mathbb{F}_p^*$ DLP transfer, and sharp $\mathbb{F}_q$-rank obstructions for $q \ge 7$. | — |
| **3 (v2)** | **Breaking $L_N[1/3, 2.40]$ Unconditionally for ALL $N$, Fixed-$N$ $1.9482$, & ERH $< 1.9230$**<br>[PDF (v2)](paper/unconditional_effective_l13_factoring_v2.pdf) · [TeX (v2)](paper/unconditional_effective_l13_factoring_v2.tex) | 35 | **Theorem 1.1:** 100% unconditional effective ALL-$N$ Las Vegas factoring in **$L_N[1/3, 2.39292224 + o(1)]$ (ZERO FMM)** and **$L_N[1/3, 2.37468505 + o(1)]$ (Rect FMM $k = 5$)** ($44\times$ below prior $105$). **Theorem 1.2:** Patched $2k$-point $B_0$-smooth BV cracking Obstruction II at fixed-$N$ **$1.94823960$** with exact Kummer coverage $\mathrm{Fail}_{\mathrm{exact}}(t, k)$ and Heath–Brown power-saving / super-polynomial exception densities. **Theorem 1.3:** ERH ALL-$N$ Shifted Thin-Cell Patch beating classical GNFS ($1.9230$) at **$1.91756782$ (ZERO FMM)** / **$1.91424933$ (Rect FMM)**. Complete standalone *Annals*/*JACM* proofs. | [`WorstCaseL13`](lean/WorstCaseL13/)<br>7 files · 3,341 lines · 94 thms · **44** `#print axioms` |
| **3 (v1)** | **Worst-Case ALL-$N$ $L_N[1/3, 3.8854]$ & Almost-All Deterministic $L_N[1/3]$ Factoring**<br>[PDF (v1)](paper/unconditional_effective_l13_factoring.pdf) · [TeX (v1)](paper/unconditional_effective_l13_factoring.tex) | 32 | Unconditional effective worst-case ALL-$N$ Las Vegas $L_N[1/3, 3.88535369 + o(1)]$ **and** uniform effective almost-all deterministic $L_N[1/3 + o(1)]$ / $L_N[1/3, 46{,}158 + o(1)]$ factoring, plus the Genus–Discriminant–Norm Conservation Dichotomy and Ray Class Group bypass. | [`WorstCaseL13`](lean/WorstCaseL13/)<br>(direct companion to v1) |
| **4** | **Deterministic $L_p[1/2, 1/\sqrt{2}]$ QNR & $\exp((181.6 + o(1)) L^{2/3} L_2)$ Worst-Case Factoring**<br>[PDF](paper/unconditional_deterministic_l23_factoring_and_l12_qnr.pdf) · [TeX](paper/unconditional_deterministic_l23_factoring_and_l12_qnr.tex) | 27 | Unconditional effective deterministic **$L_p[1/2, \frac{1}{\sqrt{2}} + o(1)]$** (`0.7071`, pure Minkowski) and **$L_p[1/2, \sqrt{1887/3778} + o(1)]$** (`0.7067`, BHM) QNR & order splitting (plus Cor. 1.2 deterministic $\mathbb{F}_p[x]$ factoring via IKRS 2012), universal $\alpha = 1/2$ conservation / Stirling floor $\frac{\sqrt{e}}{2} p^{1/4}\ln p$, and $c_{\mathrm{LP}}$-free worst-case deterministic **$\exp((181.6 + o(1))(\ln N)^{2/3}\ln\ln N)$** factoring. | [`Paper4Det`](lean/Paper4Det/)<br>7 files · 2,558 lines · 114 thms · **46** `#print axioms` |
| **5** | **Prime-Root Number Systems, the 26-Radical Theorem, Open-Viro Rigidity & $+1$-Shift Dynamics**<br>[PDF](paper/primeroot_number_systems_and_26_radicals.pdf) · [TeX](paper/primeroot_number_systems_and_26_radicals.tex) | 30 | Two independent unconditional proofs of the exact **26-element complex pure-radical $+1$-classification**, characteristic trichotomy & zero-UFD Open-Viro $+1$-closure uniqueness of $\mathbb{N}_{>0}$, exact 4-vs-3 prime-omission classification, 2-adic free-monoid impossibility, spectral dynamics of $T_{+1}$ (Markov Ramanujan spectrum, $\sigma = 1$ zeta-pole transition, $(-1)$-resolvent zeta-zero orthogonality, Balmer–Rydberg discrete spectrum $\lambda_k^{(\infty)}(\sigma) - 2 \sim \sigma^2/(4k^2)$), and Stewart–Yu vs. LTE curvature chasm. | [`PrimeRoot`](lean/PrimeRoot/)<br>6 files · 6,639 lines · 126 thms · **25** `#print axioms` |
| **6** | **Elementary Unconditional Regev Quantum Factoring & DLP with Zero $L$-Functions**<br>[PDF](paper/unconditional_elementary_regev_quantum_factoring.pdf) · [TeX](paper/unconditional_elementary_regev_quantum_factoring.tex) | 17 | Zero-$L$-function (5-line $2k$-th moment) unconditional proof of Regev quantum factoring & DLP via Rebalanced Blocked-RV achieving **$O(n^{3/2}\log^{5/2} n)$ gates/call, $O(n\log n)$ qubits, and $O(\sqrt{n/\log n})$ calls** (simultaneously improving Pilatte 2026 in gates, qubits, and calls), $O(n)$-qubit Regime B1, $L^1$ Positive Discrete Gaussian $2\times$ exponent slash ($e^{2.720 d}$ / $e^{2.692 L_{\mathrm{scale}}}$ explicit), and the 3-way Dickman–Minkowski–Moment conservation barrier. | [`RegevQuantum`](lean/RegevQuantum/)<br>5 files · 1,826 lines · 48 thms · **36** `#print axioms` |

---

## Lean 4.37.1 Formalizations ([`lean/`](lean/))

All five companion libraries build together under a single workspace toolchain (`leanprover/lean4:v4.37.1` + Mathlib `v4.37.1`) with **`0` errors, `0` `sorry`, `0` `admit`, `0` `native_decide`, and `0` custom `axiom` declarations**:

| Library | Root Module | Files | Lines | Proved Theorems / Lemmas | Audited `#print axioms` | Core Verified Content |
| :--- | :--- | :-: | :-: | :-: | :-: | :--- |
| **`AlmostAllL12`** | [`AlmostAllL12.lean`](lean/AlmostAllL12.lean) | 15 | 5,396 | 88 | **64 / 64** | Paper #1 `TM2ComputableInTime` statement, published-input interface, MGG/Rozenman–Vadhan derandomized squaring, dyadic Fejér/Weyl minor arcs, CRT involution (incl. $p=2$), Parseval/Three-Zone assembly, PSD Loewner dominance, monotone peeling, odd-part class-group powering |
| **`WorstCaseL13`** | [`WorstCaseL13.lean`](lean/WorstCaseL13.lean) | 7 | 3,341 | 94 | **44 / 44** | Paper #3 non-monic projective cancellation, two-field ray-class congruence, Möbius odd-part splitting, Toeplitz decoupling, Gauss's Lemma kernel-sublattice duality, Chebyshev interlacing, Weil/Legendre splitting |
| **`Paper4Det`** | [`Paper4Det.lean`](lean/Paper4Det.lean) | 7 | 2,558 | 114 | **46 / 46** | Paper #4 Walsh–Hadamard Bochner PSD, Zero-Biquadratic Norm-2 Collapse, telescoping weight-$\le 2$ basis propagation, elementary prime-shell smoothness, exact rational LP dual $(2/3, 1/3, 1/3, 2/3)$ & $\exp(O(L^{2/3} L_2))$ certificates |
| **`RegevQuantum`** | [`RegevQuantum.lean`](lean/RegevQuantum.lean) | 5 | 1,826 | 48 | **36 / 36** | Paper #6 zero-$L$-function $2k$-th moment prime-tuple collision bound, $L^1$ Positive Discrete Gaussian & Banaszczyk lattice bounds, Rebalanced Blocked-RV gate/qubit/call tradeoffs, explicit arithmetic witnesses |
| **`PrimeRoot`** | [`PrimeRoot.lean`](lean/PrimeRoot.lean) | 6 | 6,639 | 126 | **25 / 25** | Paper #5 prime-lattice orthogonality & $d_{\mathrm{rad}}$ metric, characteristic trichotomy, Open-Viro $+1$-closure uniqueness of $\mathbb{N}_{>0}$, 4-vs-3 prime omission, 2-adic impossibility, exact 26-element complex radical classification, $+1$-shift unitary equivalence, Størmer nilpotency/spectral radius, Cauchy entanglement, LTE curvature, Jacobi tent variational positivity |
| **Total** | **`lakefile.toml`** | **40** | **19,760** | **470** | **215 / 215** | **100% strictly on `[propext, Classical.choice, Quot.sound]`** |

_Scope note:_ Each Lean library formally verifies the self-contained algebraic, combinatorial, lattice, CRT, spectral, and linear-algebraic core (and theorem interfaces) of its companion paper; standard published analytic number theory inputs (zero-free regions, character-sum estimates, smooth-number asymptotics) and bit-level Turing-machine/quantum-circuit compilation remain at the stated interface boundaries documented inside each manuscript.

### Building & Auditing All 5 Lean Libraries

Requires [elan](https://github.com/leanprover/elan) (automatically installs `leanprover/lean4:v4.37.1` from [`lean/lean-toolchain`](lean/lean-toolchain)):

```bash
cd lean
lake exe cache get   # download prebuilt Mathlib v4.37.1 .olean cache
lake build           # builds all 5 defaultTargets (8,413 jobs, 0 errors, 0 sorry)

# Verify all 215 headline theorems depend strictly on [propext, Classical.choice, Quot.sound]:
lake env lean AlmostAllL12/AxiomsCheck.lean
lake env lean WorstCaseL13/WitnessAndAxioms.lean
lake env lean Paper4Det/Paper4WitnessAndAxioms.lean
lake env lean RegevQuantum/WitnessAndAxioms.lean
lake env lean PrimeRoot/Main.lean
```

---

## Reproducing the Manuscripts & Computational Verification Suites

### Compile Any LaTeX Manuscript

Every `.tex` file in [`paper/`](paper/) uses only standard TeX Live / Overleaf AMS packages with embedded bibliographies:

```bash
cd paper
tectonic unconditional_effective_l13_factoring_v2.tex
# or compile all 8 manuscripts:
for f in *.tex; do tectonic "$f"; done
```

### Run Companion Verification & Audit Scripts (Python 3)

Every paper's numerical tables, exact integer / algebraic identities, and live end-to-end demonstrations are backed by standalone scripts in [`scratch/`](scratch/) (all verified exit `0`):

```bash
# Paper #1 (v1 & v2) — Almost-All Deterministic L_N[1/2] Factoring
python3 scratch/almost-all-l12-parity.py
python3 scratch/almost-all-l12-hdiag.py
python3 scratch/referee-audit-l12.py
python3 scratch/paper1-strengthen.py
python3 scratch/referee-audit-paper1-v2.py

# Paper #2 — Almost-All Deterministic L_D[1/2] Class-Group {2,3,5}-Sylow Structure
python3 scratch/paper2-cl-dlp.py
python3 scratch/paper2-fq-rank.py
python3 scratch/referee-audit-paper2.py

# Paper #3 (v1 & v2) — Unconditional Effective L_N[1/3] Factoring (ALL-N 2.3929/2.3747, 1.9482, ERH 1.9142)
python3 scratch/w1b-constant-crusher.py
python3 scratch/door3-obstruction1-reciprocity-and-regulator-push.py
python3 scratch/push4-smooth-mod-obstruction2-gnfs.py
python3 scratch/referee-audit-paper3-v2.py

# Paper #4 — Deterministic L_p[1/2, 1/sqrt(2)] QNR & exp(181.6 L^{2/3} L_2) Factoring
python3 scratch/push3-det-qnr-and-l23-crusher.py

# Paper #5 — Prime-Root Number Systems, 26 Radicals, Open-Viro Rigidity & +1-Shift Spectrum
python3 scratch/door5-primeroot-deep-structure.py
python3 scratch/primeroot-dir1-plus1-flow.py
python3 scratch/primeroot-dir2-rigidity-hyperfields.py
python3 scratch/primeroot-dir3-extensions-adeles.py

# Paper #6 — Elementary Zero-L-Function Unconditional Regev Quantum Factoring
python3 scratch/door2-unconditional-regev-quantum-factoring.py
```

---

## Repository Layout

```text
.
├── paper/                                # 6 papers (8 compiled AMS LaTeX .tex/.pdf preprints, 264 pp.)
│   ├── almost_all_deterministic_l12_factoring_v2.{tex,pdf}        # Paper #1 v2 (46 pp.)
│   ├── almost_all_deterministic_l12_factoring.{tex,pdf}           # Paper #1 v1 archive (45 pp.)
│   ├── almost_all_deterministic_class_group_structure.{tex,pdf}   # Paper #2 (32 pp.)
│   ├── unconditional_effective_l13_factoring_v2.{tex,pdf}         # Paper #3 v2 (35 pp.)
│   ├── unconditional_effective_l13_factoring.{tex,pdf}            # Paper #3 v1 (32 pp.)
│   ├── unconditional_deterministic_l23_factoring_and_l12_qnr.{tex,pdf} # Paper #4 (27 pp.)
│   ├── primeroot_number_systems_and_26_radicals.{tex,pdf}         # Paper #5 (30 pp.)
│   ├── unconditional_elementary_regev_quantum_factoring.{tex,pdf} # Paper #6 (17 pp.)
│   └── README.md
├── lean/                                 # 5 zero-sorry Lean 4.37.1 + Mathlib 4 libraries (19,760 lines)
│   ├── AlmostAllL12.lean  & AlmostAllL12/
│   ├── WorstCaseL13.lean  & WorstCaseL13/
│   ├── Paper4Det.lean     & Paper4Det/
│   ├── RegevQuantum.lean  & RegevQuantum/
│   ├── PrimeRoot.lean     & PrimeRoot/
│   ├── lakefile.toml
│   └── lean-toolchain
├── scratch/                              # Companion verification scripts, audits & barrier probes
├── RESEARCH_SUMMARY.md                   # Chronological lab log & negative-result / barrier catalog
├── CITATION.cff                          # GitHub / Zenodo citation metadata
├── LICENSE                               # MIT License
└── readme.md
```

---

## Citation & Archiving

Use GitHub's **"Cite this repository"** button (powered by [`CITATION.cff`](CITATION.cff)) or cite the repository / Zenodo release archive directly. Released under the [MIT License](LICENSE).
