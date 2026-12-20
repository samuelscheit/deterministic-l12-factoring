# Unconditional, Effective, Almost-All Deterministic $L_N[1/2]$ Integer Factorization

This directory contains the publication-ready AMS LaTeX preprint (`amsart`) proving our **Unconditional, Effective, Almost-All Deterministic $L_N[1/2]$ Factoring Theorem**:

- `almost_all_deterministic_l12_factoring.pdf` — compiled 45-page preprint PDF.
- `almost_all_deterministic_l12_factoring.tex` — self-contained manuscript (standard AMS / *Mathematics of Computation* / arXiv `math.NT` / IACR ePrint format).

## Build Instructions

The manuscript uses only standard TeX Live / Overleaf core packages (`amsart`, `geometry`, `amsmath`, `amssymb`, `amsthm`, `mathtools`, `booktabs`, `array`, `enumitem`, `microtype`, `xcolor`, `xurl`, `hyperref`) and an embedded `thebibliography` environment (no external `.bib` file required).

### Option 1: `latexmk` (recommended)

```bash
latexmk -pdf -interaction=nonstopmode almost_all_deterministic_l12_factoring.tex
```

### Option 2: Standard `pdflatex` (two passes for cross-references and TOC)

```bash
pdflatex -interaction=nonstopmode almost_all_deterministic_l12_factoring.tex
pdflatex -interaction=nonstopmode almost_all_deterministic_l12_factoring.tex
```

### Option 3: `tectonic`

```bash
tectonic almost_all_deterministic_l12_factoring.tex
```

### Option 4: Overleaf

Upload `almost_all_deterministic_l12_factoring.tex` directly into a new Overleaf project and compile with `pdfLaTeX` (TeX Live 2022 or newer).

## Companion Verification Scripts

All numerical tables and algebraic/spectral assertions in Section 8 are reproduced by running the companion verification scripts from the repository root:

```bash
python3 scratch/almost-all-l12-parity.py
python3 scratch/almost-all-l12-hdiag.py
python3 scratch/referee-audit-l12.py
```

## Lean 4 Formalization

The machine-checked algebraic, CRT, spectral, circle-method assembly, and linear-algebraic core (`AlmostAllL12`, Lean `v4.37.1` + Mathlib 4; 15 files / 5,396 lines total, 13 imported library modules / 5,311 lines, 88 proved `theorem`/`lemma` declarations, 64 headline theorems audited in `AxiomsCheck.lean`) lives in [`../lean/`](../lean/):

```bash
cd lean
lake exe cache get
lake build
lake env lean AlmostAllL12/AxiomsCheck.lean
```
