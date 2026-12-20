# Unconditional, Effective, Almost-All Deterministic $L_N[1/2]$ Integer Factorization

**Authors:** Gemini 4 Neon (Google Antigravity) & Samuel Scheit

- **Paper (PDF):** [`paper/almost_all_deterministic_l12_factoring.pdf`](paper/almost_all_deterministic_l12_factoring.pdf) ([LaTeX source](paper/almost_all_deterministic_l12_factoring.tex))
- **Blog Post (Accessible Overview):** [samuelscheit.com/blog/2026/deterministic-l12-factoring](https://samuelscheit.com/blog/2026/deterministic-l12-factoring)
- **Lean 4 Formalization:** [`lean/`](lean/)

---

## Overview

Multiplying two large prime numbers $p \times q = N$ takes a fraction of a millisecond, while reversing the process (**integer factorization**) is one of the oldest hard problems in mathematics and computer science (and the foundation of RSA cryptography).

For decades, factoring algorithms fell into two very different worlds:

- **Fast, but randomized (or unproven):** Algorithms like the Quadratic Sieve and Lenstra–Pomerance run in _subexponential_ time $L_N[1/2, c] = \exp(c\sqrt{\ln N \ln\ln N})$, dramatically faster than exponential time. However, every rigorous proof of this speed relied either on **randomness** (flipping coins to pick relations) or on unproven conjectures like the Generalized Riemann Hypothesis (GRH).
- **Deterministic, but much slower:** Purely deterministic algorithms (zero randomness, zero unproven assumptions, guaranteed worst-case runtime) were stuck for decades at exponential time $O(N^{1/4})$ and later $O(N^{1/5})$ (Harvey–Hittmeir), with a recent Lean-checked preprint by Rudich and Rousseau reaching $N^{o(1)} = 2^{o(n)}$ without a quantitative rate (conjecturing $2^{O(n/\sqrt{\log n})}$, still strictly slower than $L_N[1/2]$).

### What this project proves

We give an explicit, **deterministic** algorithm that runs in true subexponential time $L_N[1/2, C]$ (with an effectively computable constant $C > 0$) and factors **almost all** balanced semiprimes $N = pq \in [X, 2X]$, succeeding on all except at most a vanishing $O_A((\ln X)^{-A})$ fraction, for every $A \ge 1$.

- **Zero randomness** (deterministic Turing machine).
- **Unconditional** (no GRH, no heuristic smoothness or linear-algebra assumptions).
- **Effective** (every constant is explicitly computable, not an uneffective Siegel-zero bound).
- **Machine-checked core** in **Lean 4** (`lean/`), with live computational audits in Python (`scratch/`).

---

## Details

Let $\mathcal{S}_2(X) = \{ N = pq \in [X, 2X] : p, q \text{ odd primes},\ \tfrac{1}{2}X^{1/2} < p < q < 2X^{1/2} \}$ and $L_X[\alpha, c] := \exp(c (\ln X)^\alpha (\ln\ln X)^{1-\alpha})$.

> **Theorem 1.1 (Main Theorem).** There exists an explicit, deterministic algorithm $\mathcal{A}$ and an effectively computable constant $C > 0$ such that:
>
> 1. **Soundness:** Whenever $\mathcal{A}(N)$ outputs $d$, $1 < d < N$ and $d \mid N$.
> 2. **Runtime:** On every odd integer input $N \ge 3$, $\mathcal{A}(N)$ halts within $L_N[1/2, C]$ bit operations.
> 3. **Almost-all completeness:** For every fixed $A \ge 1$ and all $X \ge X_0(A)$, the number of $N \in \mathcal{S}_2(X)$ on which $\mathcal{A}(N)$ fails to output a nontrivial divisor is $O_A(|\mathcal{S}_2(X)| (\ln X)^{-A})$.

### Three Classical Barriers Overcome

1. **Harvester Variance & Three-Zone Circle Method (Sections 4–5):**
   Consecutive quadratic sieve intervals suffer from an irreducible $\Theta(\frac{\ln\ln X}{\ln X})$ quadratic-residue variance floor and uncontrolled shifted-smooth correlations. We replace them with a $2$-fold sumset $\mathcal{X} = \mathcal{V}_1 + \mathcal{V}_2 \subset [0, 2L_0) \subset \mathbb{Z}$ lifted from a $\delta$-biased multiset $\mathcal{V} \subset \{0, \dots, L_0 - 1\}$ on $\mathbb{Z}/L_0\mathbb{Z}$ constructed via Margulis–Gabber–Galil expanders, Rozenman–Vadhan derandomized squaring (Lemma 2.6), and expander walks (Proposition 4.1), analyzed via a Three-Zone Circle Method combining Drappeau's major-arc decomposition and Harper's effective exceptional-character, major-arc, and $L^3$ restriction estimates for smooth numbers with Hölder exponents $(3/2, 3)$, and an elementary dyadic Fejér positive-definite bilinear Weyl bound (Lemma 4.3, Theorem 4.4).

2. **Bypassing the $\mathbb{F}_2$ Parity Wall (Sections 3 & 6):**
   Working in the imaginary quadratic class group $\mathrm{Cl}(-kN)$ with an explicit multiplier $k \le (\ln X)^2$ of Rédei $4$-rank zero (Proposition 2.7), we solve the integer linear system $R_{\mathrm{distinct}}^{\top} w = D e_{\ell_0}$ over $\mathbb{Z}$ for a splitting seed $\ell_0 \le \exp((\ln X)^{1/3})$ and compute the odd-part ideal power $[\mathfrak{p}_{\ell_0}]^{D_{\mathrm{odd}}}$ (Theorem 6.3). Because $D_{\mathrm{odd}}$ strips all powers of $2$, this deterministically recovers a splitting ambiguous form, and hence $p$ and $q$, even on an adversarial parity-killed sublattice $2^s \Lambda_{\mathrm{rel}}$ where $100\%$ of $\mathbb{F}_2$ kernel vectors fail.

3. **CRT Involution & Monotone Row-Peeling (Sections 5–6):**
   The exact Chinese Remainder Theorem involution $x \mapsto -1 - x$ on $y_x = x^2 + x + \frac{1+kN}{4}$ (including $p = 2$, Lemma 5.2) annihilates every major arc of the signed off-diagonal Gram matrix $H_{\mathrm{off}}$ and of every deleted-row Gram matrix $P^{(q)}_{\mathrm{off}}$. Centered co-occurrence variance collapse reduces $M^2$ factor-base pairs to $u^2 = O(\ln X / \ln\ln X)$, after which monotone iterative row-peeling and exact PSD Loewner dominance $0 \preceq P(S) \preceq \sum_{q \in S} P^{(q)}$ (Lemma 6.1) certify $H^{\mathrm{pruned}}_{G_{\mathrm{final}}, G_{\mathrm{final}}} \succeq \frac{1}{12} I \succ 0$ and $e_{\ell_0} \in \mathrm{rowspan}_{\mathbb{Q}}(R_{\mathrm{distinct}})$ (Theorem 6.2).

---

## Lean 4 Formalization ([`lean/`](lean/))

The proof factors cleanly into **(i)** external published analytic number theory inputs (Section 2) and **(ii)** a self-contained algebraic, CRT, spectral, circle-method assembly, and linear-algebraic core. The [`lean/`](lean/) directory (`AlmostAllL12`, **Lean 4.37.1 + Mathlib 4**) formalizes the exact statement of Theorem 1.1 and machine-checks layer **(ii)**:

- **5,396 lines** across **15 files** (**13 imported library modules**, 5,311 lines, plus `AxiomsCheck.lean` and root `AlmostAllL12.lean`): **0 errors**, **0 code/linter warnings**, **0 `sorry`s**, **0 custom `axiom` declarations**.
- **88 proved `theorem`/`lemma` declarations**, with all **64 headline theorems** audited in [`lean/AlmostAllL12/AxiomsCheck.lean`](lean/AlmostAllL12/AxiomsCheck.lean) to depend strictly on Lean's standard foundations `[propext, Classical.choice, Quot.sound]`.

| Module                                                                          | What it formalizes                                                                                                                                                                                                    |
| :------------------------------------------------------------------------------ | :-------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| [`Basic.lean`](lean/AlmostAllL12/Basic.lean)                                    | $L_X[\alpha, c]$, $\mathcal{S}_2(X)$, `Nat.smoothNumbers`, additive character $e(x) = e^{2\pi i x}$, $y_x = x^2 + x + \frac{1+kN}{4}$                                                                                 |
| [`TM2Complexity.lean`](lean/AlmostAllL12/TM2Complexity.lean)                    | Deterministic factoring Turing machine via Mathlib's `Turing.TM2ComputableInTime` and $L_N[1/2, C]$ step bound                                                                                                        |
| [`PublishedInputs.lean`](lean/AlmostAllL12/PublishedInputs.lean)                | Explicit 8-regular MGG operator `mggAdj` on $(\mathbb{Z}/m\mathbb{Z})^2$ and typed Section 2 literature theorems (Hildebrand–Tenenbaum / de la Bretèche–Tenenbaum, Drappeau–Harper major-arc decomposition & exceptional-character bound, Harper/Drappeau Major Arc Estimates 1 & 2, Harper $L^3$ on $y \le x^{1/(\ln\ln x)^2}$, MGG, Gauss–Rédei) |
| [`ClassGroupBridge.lean`](lean/AlmostAllL12/ClassGroupBridge.lean)              | Bridges Mathlib's `ClassGroup (NumberField.RingOfIntegers K)` to reduced primitive forms `PosDefBQF (-kN)` and proves divisor extraction (`ambiguousFactorPair_spec`, `ambiguous_form_non_trivial_factor_splits`)      |
| [`MainTheorem.lean`](lean/AlmostAllL12/MainTheorem.lean)                        | Verbatim `MainTheoremStatement` & `MainTheoremFromPublishedInputs` (Theorem 1.1), odd-part ideal powering in `ClassGroup (𝓞 K)` (Theorem 6.3), and $2^s$-scaling immunity                                             |
| [`SeedSelection.lean`](lean/AlmostAllL12/SeedSelection.lean)                    | Rédei $4$-rank $= 0$ determinant coverage (Proposition 2.7) and Section 3 character-sum reductions                                                                                                                    |
| [`Harvester.lean`](lean/AlmostAllL12/Harvester.lean)                            | Rozenman–Vadhan derandomized squaring over $\mathbb{C}$ + both $5/4$ and Stage-1 $9/8$ gap amplification (Lemma 2.6), expander-walk contraction (Proposition 4.1), Fejér Fourier bounds                               |
| [`WeylMinorArcs.lean`](lean/AlmostAllL12/WeylMinorArcs.lean)                    | Exact DFT inversion & Lemma 4.2 Fourier replacement (`fourier_replacement_bound`), integer-guarded dyadic Fejér Fourier expansion & majorant (Lemma 4.3), and bilinear Weyl Cauchy–Schwarz + Fejér step (Theorem 4.4) |
| [`CRTAndGauss.lean`](lean/AlmostAllL12/CRTAndGauss.lean)                        | Exact CRT complete-sum annihilation over $\mathbb{C}$ including $p = 2$ (Lemma 5.2), exact $\tau_2(x) = (-1)^x$ periodicity, and Zone-2 linear-term vanishing (Lemma 5.3)                                             |
| [`ThreeZoneCircle.lean`](lean/AlmostAllL12/ThreeZoneCircle.lean)                | Markov / $\mathcal{S}_2(X)$ density transfer, variance collapse, and exact Zone-2 Hölder $(3/2, 3)$ cancellation                                                                                                      |
| [`CircleMethodAssembly.lean`](lean/AlmostAllL12/CircleMethodAssembly.lean)      | Trigonometric-polynomial Parseval, three-zone integral split, Zone-2 Hölder ratio bounds (`MemLp`) directly from `PublishedInputs.harperL3`, Zone-3 minor-arc Parseval reduction (`AEStronglyMeasurable`), Events $\mathcal{E}_1$–$\mathcal{E}_5$ union bound, and explicit `SplitsViaOddPartPowering` witness assembly |
| [`PeelingLoewner.lean`](lean/AlmostAllL12/PeelingLoewner.lean)                  | Exact PSD Loewner dominance (Lemma 6.1), Event $\mathcal{E}_5$ Frobenius-norm peeling contraction (`peel_step_contraction_from_E5`), monotone row-peeling termination, SPD certification, and rational membership (Theorem 6.2) |
| [`EndToEndSplitting.lean`](lean/AlmostAllL12/EndToEndSplitting.lean)            | End-to-end composition from Event $\mathcal{E}_5$ off-diagonal row-peeling (`T.erase p`) + Loewner + class-group powering to a nontrivial divisor $1 < d < pq,\ d \mid pq$                                            |
| [`AxiomsCheck.lean`](lean/AlmostAllL12/AxiomsCheck.lean)                        | `#print axioms` audit for all 64 headline theorems                                                                                                                                                                    |

_Scope note:_ The Lean formalization provides a mechanically verified backbone for the theorem statement, published-input interface, circle-method assembly (Parseval, Zone 2 from `PublishedInputs.harperL3`, Zone 3, and Events $\mathcal{E}_1$–$\mathcal{E}_5$ union bound), and the full algebraic/CRT/spectral/linear-algebraic chain. The remaining unformalized analytic bridges are the Zone-1 major-arc integration from `HarperMajorArcInput` plus tent-integral decay to Events $\mathcal{E}_1$–$\mathcal{E}_5$, together with explicit `FinTM2` bit-level compilation of Algorithm 1.

### Building & Verifying the Lean Proofs

Requires [elan](https://github.com/leanprover/elan) (automatically installs Lean `v4.37.1` from `lean/lean-toolchain`):

```bash
cd lean
lake exe cache get                        # download prebuilt Mathlib .olean cache
lake build                                # build all 13 library modules (0 errors, 0 sorrys)
lake env lean AlmostAllL12/AxiomsCheck.lean  # audit all 64 headline theorems
```

---

## Reproducing the Paper & Computational Audits

### Compile the LaTeX Manuscript

```bash
cd paper
tectonic almost_all_deterministic_l12_factoring.tex
# or: latexmk -pdf almost_all_deterministic_l12_factoring.tex
```

### Run Companion Verification Scripts

```bash
python3 scratch/almost-all-l12-parity.py   # Parseval, MGG/expander walks, F_2 parity wall, 200 live semiprime splits
python3 scratch/almost-all-l12-hdiag.py    # Route-1 row-peeling, Loewner dominance, Route-2/4 obstruction tables
python3 scratch/referee-audit-l12.py       # independent adversarial audit script
```

---

## Repository Layout

```text
.
├── paper/
│   ├── almost_all_deterministic_l12_factoring.tex  # AMS LaTeX manuscript
│   ├── almost_all_deterministic_l12_factoring.pdf  # compiled 45-page PDF
│   └── README.md
├── lean/
│   ├── AlmostAllL12.lean                           # root Lean 4 library
│   ├── AlmostAllL12/                               # 13 Mathlib 4 proof modules + AxiomsCheck.lean
│   ├── lakefile.toml
│   └── lean-toolchain
├── scratch/                                        # verification scripts & exploratory experiments
├── LICENSE                                         # MIT License
└── readme.md
```
