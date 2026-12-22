# Manuscripts (`paper/`)

This directory contains all **9 research papers** (**17 compiled AMS LaTeX preprints**, 685 pages total, preserving v1–v4 lineage). Every latest manuscript revision is final-locked at **`0 FATAL / 0 MAJOR / 0 MINOR / 0 COSMETIC`**, builds with zero errors, zero warnings, and zero overfull `\hbox`es via `tectonic`, and is verified by independent adversarial Python audit scripts and (for 5 of the 9 papers) zero-`sorry` Lean `v4.37.1` + Mathlib 4 libraries in [`../lean/`](../lean/).

## Manuscript Index

| # | Latest Manuscript (`PDF` / `TeX`) | Pages | Headline Theorems | Lean 4 Library | Primary Lock & Audit Scripts |
| :-: | :--- | :-: | :--- | :--- | :--- |
| **1 (v2)** | [`almost_all_deterministic_l12_factoring_v2.pdf`](almost_all_deterministic_l12_factoring_v2.pdf) ([`.tex`](almost_all_deterministic_l12_factoring_v2.tex)) | 46 | Unconditional effective almost-all deterministic $L_N[1/2, 6 + o(1)]$ factoring with super-polylogarithmic exceptional set *(supersedes [v1](almost_all_deterministic_l12_factoring.pdf), 45 pp.)* | [`AlmostAllL12`](../lean/AlmostAllL12/) (5,396 lines, 64 `#print axioms`) | `paper1-strengthen.py`, `referee-audit-paper1-v2.py` |
| **2** | [`almost_all_deterministic_class_group_structure.pdf`](almost_all_deterministic_class_group_structure.pdf) ([`.tex`](almost_all_deterministic_class_group_structure.tex)) | 32 | Unconditional effective almost-all deterministic $L_D[1/2, 6.5]$ exact $\{2,3,5\}$-Sylow structure of $\operatorname{Cl}(-D)$, $\mathbb{F}_p^*$ DLP transfer, and sharp $\mathbb{F}_q$-rank obstructions ($q \ge 7$) | — | `paper2-cl-dlp.py`, `paper2-fq-rank.py`, `referee-audit-paper2.py`, `referee-reaudit-paper2.py` |
| **3 (v4)** | [`unconditional_effective_l13_factoring_v4.pdf`](unconditional_effective_l13_factoring_v4.pdf) ([`.tex`](unconditional_effective_l13_factoring_v4.tex)) | 61 | Unconditional effective ALL-$N$ Las Vegas factoring in $L_N[1/3, 2.3929]$ (zero FMM) / $2.37429$ (rect FMM $k=6.74$); 100% unconditional Stage-2 Hybrid BV; shrinking-strip $(L_2/L)^{1/3}$ collapse & `(H-A)`/`(H-B)` decoupling beating GNFS at $1.9176$ / $1.91395$ *(supersedes [v3](unconditional_effective_l13_factoring_v3.pdf) 49 pp., [v2](unconditional_effective_l13_factoring_v2.pdf) 36 pp.; [v1](unconditional_effective_l13_factoring.pdf) 32 pp. companion adds almost-all det. $L_N[1/3 + o(1)]$)* | [`WorstCaseL13`](../lean/WorstCaseL13/) (3,341 lines, 44 `#print axioms`) | `referee-audit-paper3-v4.py`, `referee-r2-lock-paper3-v4.py`, `referee-r3-lock-paper3-v4.py` |
| **4 (v2)** | [`unconditional_deterministic_l23_factoring_and_l12_qnr_v2.pdf`](unconditional_deterministic_l23_factoring_and_l12_qnr_v2.pdf) ([`.tex`](unconditional_deterministic_l23_factoring_and_l12_qnr_v2.tex)) | 42 | Unconditional effective GRH-free worst-case deterministic factoring in literal $L_N[2/3, (4000/3)^{1/3}] = 11.0064$ time & $L_N[1/3, 4.8457]$ space; macro $\theta^* = 2/3$ & contracted-search duals; deterministic $L_p[1/2, 1/\sqrt{2}]$ QNR *(supersedes [v1](unconditional_deterministic_l23_factoring_and_l12_qnr.pdf), 27 pp.)* | [`Paper4Det`](../lean/Paper4Det/) (2,969 lines, 146 thms, 54 `#print axioms`) | `referee-audit-phase2b-l23.py`, `referee-audit-paper4-v2.py`, `referee-reaudit-paper4-v2.py` |
| **5 (v2)** | [`primeroot_number_systems_and_26_radicals_v2.pdf`](primeroot_number_systems_and_26_radicals_v2.pdf) ([`.tex`](primeroot_number_systems_and_26_radicals_v2.tex)) | 53 | Exact 26-radical classification, Open-Viro rigidity, $+1$-shift spectral theory & Balmer–Rydberg law, plus formally certified Theorems A–N eliminating $x_0 = \sqrt{2}$, all $\mathbb{Z}[1/q_1, 1/q_2]$, radical trinomials, and 2-cycles on $(1, \phi)$ *(supersedes [v1](primeroot_number_systems_and_26_radicals.pdf), 31 pp.)* | [`PrimeRoot`](../lean/PrimeRoot/) (20,004 lines, 349 thms, 89 `#print axioms`) | `referee-audit-paper5-v2.py`, `referee-r2-lock-paper5-v2.py`, `referee-r3-lock-paper5-v2.py` |
| **6** | [`unconditional_elementary_regev_quantum_factoring.pdf`](unconditional_elementary_regev_quantum_factoring.pdf) ([`.tex`](unconditional_elementary_regev_quantum_factoring.tex)) | 17 | Elementary zero-$L$-function unconditional Regev quantum factoring & DLP in $O(n^{3/2}\log^{5/2} n)$ gates/call, $O(n\log n)$ qubits, $O(\sqrt{n/\log n})$ calls (and $O(n)$-qubit Regime B1), explicit $e^{2.720 d}$ $L^1$ Gaussian bound | [`RegevQuantum`](../lean/RegevQuantum/) (1,826 lines, 36 `#print axioms`) | `door2-unconditional-regev-quantum-factoring.py`, `referee-audit-paper6-regev.py` |
| **7 (v2)** | [`smale_fourth_problem_tau_and_factoring_conservation_v2.pdf`](smale_fourth_problem_tau_and_factoring_conservation_v2.pdf) ([`.tex`](smale_fourth_problem_tau_and_factoring_conservation_v2.tex)) | 55 | Intermediate Shub–Smale $\tau$-conjecture, separated single-output $\tau_{\mathrm{sep}}^{(1)}(M;\eta) \le L_M[2/3]\eta^{-2}$, finite-$k$ integer-root world records (`32/60/90/120`), $C_{\mathrm{trans}}(K)$ jump law, non-holonomic $c = 2$ seal, and arithmetic uniform Bombieri–Lang $\implies \tau \implies \mathrm{VP}_{\mathbb{C}} \neq \mathrm{VNP}_{\mathbb{C}}$ *(supersedes [v1](smale_fourth_problem_tau_and_factoring_conservation.pdf), 38 pp.)* | — | `referee-audit-paper7-v2.py`, `referee-r2-lock-paper7-v2.py` |
| **8** | [`grh_free_l216_streaming_kidx_factoring.pdf`](grh_free_l216_streaming_kidx_factoring.pdf) ([`.tex`](grh_free_l216_streaming_kidx_factoring.tex)) | 20 | GRH-free effective $\exp(O(L^{2/3} L_2^{1/6}))$ deterministic factoring in $L_N[1/3]$ space via one-pass $O(\log N)$-space streaming $K_{\mathrm{idx}}$ elimination and complete 4D box-masked moment closures (conditional only on OpenAI App. D / LZR BTN contraction) | — | `track-a4-shunia-korb-contraction.py`, `referee-audit-paper8.py`, `referee-reaudit-paper8.py` |
| **9 (v2)** | [`non_archimedean_factoring_conservation_v2.pdf`](non_archimedean_factoring_conservation_v2.pdf) ([`.tex`](non_archimedean_factoring_conservation_v2.tex)) | 58 | Four-Mechanism Universal Factorization Meta-Theorem, $\alpha^* = 1/3$ global product-formula & Hilbert–Macaulay sieve floor (`7,500` triples, `31` zero-gap $\mathbb{Q}$-Farkas LPs), non-holonomic $c = 2$, `P3*` non-polynomial BTN contraction seal, `P2*` circuit bedrock, and $\widetilde{O}(N^{1/4})$ blind Hurwitz batch right-GCD *(supersedes [v1](non_archimedean_factoring_conservation.pdf), 43 pp.)* | — | `referee-audit-paper9-v2.py`, `referee-r2-lock-paper9-v2.py`, `referee-r3-lock-paper9-v2.py` |

## Build Instructions

Every `.tex` file is completely self-contained (standard AMS `amsart` + embedded `thebibliography`, no external `.bib` files required) and compiles cleanly with `tectonic`, `latexmk`, or `pdflatex`:

```bash
cd paper
# Compile any single manuscript with tectonic:
tectonic unconditional_effective_l13_factoring_v4.tex

# Or compile all manuscripts:
for f in *.tex; do tectonic "$f"; done

# Or with latexmk / pdflatex (two passes):
latexmk -pdf -interaction=nonstopmode almost_all_deterministic_l12_factoring_v2.tex
```

## Lean 4.37.1 Verification

All five companion Lean 4 libraries (`46` files, `33,536` lines, `287/287` `#print axioms` strictly on `[propext, Classical.choice, Quot.sound]`, `0` `sorry`/`admit`/`native_decide`/custom axioms) build together via a single `lake build` in [`../lean/`](../lean/):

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
