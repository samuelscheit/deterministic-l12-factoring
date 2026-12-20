# Manuscripts (`paper/`)

This directory contains all **6 research papers** (**8 compiled AMS LaTeX preprints**, 264 pages total), each built with zero errors, zero warnings, zero overfull `\hbox`es, and verified by independent adversarial Python audit scripts and (for 5 of the 6 papers) zero-`sorry` Lean `v4.37.1` + Mathlib 4 libraries in [`../lean/`](../lean/).

## Manuscript Index

| # | Manuscript (`PDF` / `TeX`) | Pages | Headline Theorems | Lean 4 Library | Primary Verification Scripts |
| :-: | :--- | :-: | :--- | :--- | :--- |
| **1 (v2)** | [`almost_all_deterministic_l12_factoring_v2.pdf`](almost_all_deterministic_l12_factoring_v2.pdf) ([`.tex`](almost_all_deterministic_l12_factoring_v2.tex)) | 46 | Unconditional effective almost-all deterministic $L_N[1/2, 6 + o(1)]$ factoring with super-polylogarithmic exceptional set *(supersedes [v1](almost_all_deterministic_l12_factoring.pdf), 45 pp.)* | [`AlmostAllL12`](../lean/AlmostAllL12/) (5,396 lines, 64 `#print axioms`) | `paper1-strengthen.py`, `referee-audit-paper1-v2.py` (`almost-all-l12-parity.py`, `almost-all-l12-hdiag.py`, `referee-audit-l12.py` for v1) |
| **2** | [`almost_all_deterministic_class_group_structure.pdf`](almost_all_deterministic_class_group_structure.pdf) ([`.tex`](almost_all_deterministic_class_group_structure.tex)) | 32 | Unconditional effective almost-all deterministic $L_D[1/2]$ exact $\{2,3,5\}$-Sylow structure of $\operatorname{Cl}(-D)$, $\mathbb{F}_p^*$ DLP transfer, and sharp $\mathbb{F}_q$-rank obstructions ($q \ge 7$) | — | `paper2-cl-dlp.py`, `paper2-fq-rank.py`, `referee-audit-paper2.py` |
| **3 (v2)** | [`unconditional_effective_l13_factoring_v2.pdf`](unconditional_effective_l13_factoring_v2.pdf) ([`.tex`](unconditional_effective_l13_factoring_v2.tex)) | 35 | Unconditional effective ALL-$N$ Las Vegas factoring in $L_N[1/3, 2.3929]$ (zero FMM) / $2.3747$ (rect FMM $k=5$); fixed-$N$ $B_0$-smooth BV at $1.9482$; ERH Shifted Thin-Cell Patch beating GNFS at $1.9176$ / $1.9142$; standalone *Annals*/*JACM* proofs | [`WorstCaseL13`](../lean/WorstCaseL13/) (3,341 lines, 44 `#print axioms`) | `door3-obstruction1-reciprocity-and-regulator-push.py`, `push4-smooth-mod-obstruction2-gnfs.py`, `referee-audit-paper3-v2.py` |
| **3 (v1)** | [`unconditional_effective_l13_factoring.pdf`](unconditional_effective_l13_factoring.pdf) ([`.tex`](unconditional_effective_l13_factoring.tex)) | 32 | Unconditional effective ALL-$N$ Las Vegas $L_N[1/3, 3.8854]$ **and** uniform effective almost-all deterministic $L_N[1/3 + o(1)]$ / $L_N[1/3, 46{,}158]$ factoring, Genus–Discriminant–Norm Conservation Dichotomy | [`WorstCaseL13`](../lean/WorstCaseL13/) (3,341 lines, 44 `#print axioms`) | `w1b-constant-crusher.py`, `paper3-gnfs-l13.py` |
| **4** | [`unconditional_deterministic_l23_factoring_and_l12_qnr.pdf`](unconditional_deterministic_l23_factoring_and_l12_qnr.pdf) ([`.tex`](unconditional_deterministic_l23_factoring_and_l12_qnr.tex)) | 27 | Unconditional effective deterministic $L_p[1/2, 1/\sqrt{2}]$ (`0.7071`) / BHM `0.7067` QNR & order splitting, Cor. 1.2 deterministic $\mathbb{F}_p[x]$ factoring, and $c_{\mathrm{LP}}$-free worst-case deterministic $\exp((181.6 + o(1))(\ln N)^{2/3}\ln\ln N)$ factoring | [`Paper4Det`](../lean/Paper4Det/) (2,558 lines, 46 `#print axioms`) | `push3-det-qnr-and-l23-crusher.py` |
| **5** | [`primeroot_number_systems_and_26_radicals.pdf`](primeroot_number_systems_and_26_radicals.pdf) ([`.tex`](primeroot_number_systems_and_26_radicals.tex)) | 30 | Exact 26-element complex pure-radical $+1$-classification (two independent proofs), Open-Viro monoid rigidity & uniqueness of $\mathbb{N}_{>0}$, spectral dynamics of $T_{+1}$ (Markov spectrum, zeta-zero orthogonality, Balmer–Rydberg law), Stewart–Yu vs. LTE curvature chasm | [`PrimeRoot`](../lean/PrimeRoot/) (6,639 lines, 25 `#print axioms`) | `door5-primeroot-deep-structure.py`, `primeroot-dir1-plus1-flow.py`, `primeroot-dir2-rigidity-hyperfields.py`, `primeroot-dir3-extensions-adeles.py` |
| **6** | [`unconditional_elementary_regev_quantum_factoring.pdf`](unconditional_elementary_regev_quantum_factoring.pdf) ([`.tex`](unconditional_elementary_regev_quantum_factoring.tex)) | 17 | Elementary zero-$L$-function unconditional Regev quantum factoring & DLP in $O(n^{3/2}\log^{5/2} n)$ gates/call, $O(n\log n)$ qubits, $O(\sqrt{n/\log n})$ calls (and $O(n)$-qubit Regime B1), explicit $e^{2.720 d}$ / $e^{2.692 L_{\mathrm{scale}}}$ $L^1$ Gaussian bound | [`RegevQuantum`](../lean/RegevQuantum/) (1,826 lines, 36 `#print axioms`) | `door2-unconditional-regev-quantum-factoring.py` |

## Build Instructions

Every `.tex` file is completely self-contained (standard AMS `amsart` + embedded `thebibliography`, no external `.bib` files required) and compiles cleanly with `tectonic`, `latexmk`, or `pdflatex`:

```bash
cd paper
# Compile any single manuscript with tectonic:
tectonic unconditional_effective_l13_factoring_v2.tex

# Or compile all manuscripts:
for f in *.tex; do tectonic "$f"; done

# Or with latexmk / pdflatex (two passes):
latexmk -pdf -interaction=nonstopmode almost_all_deterministic_l12_factoring_v2.tex
```

## Lean 4.37.1 Verification

All five companion Lean 4 libraries (`40` files, `19,760` lines, `470` proved theorems/lemmas, `215/215` `#print axioms` strictly on `[propext, Classical.choice, Quot.sound]`, `0` `sorry`/`admit`/`native_decide`/custom axioms) build together via a single `lake build` in [`../lean/`](../lean/):

```bash
cd lean
lake exe cache get
lake build
lake env lean AlmostAllL12/AxiomsCheck.lean
lake env lean WorstCaseL13/WitnessAndAxioms.lean
lake env lean Paper4Det/Paper4WitnessAndAxioms.lean
lake env lean RegevQuantum/WitnessAndAxioms.lean
lake env lean PrimeRoot/Main.lean
```
