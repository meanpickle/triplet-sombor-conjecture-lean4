# Resolution and Lean 4 Formalization of Ding–Zuo–Jahanbani Conjecture 2 on the Triplet Sombor Index

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25088743.svg)](https://doi.org/10.5281/zenodo.25088743)
[![Lean 4](https://img.shields.io/badge/Lean%204-v4.36.0-blue)](https://github.com/meanpickle/triplet-sombor-conjecture-lean4/tree/main/lean_tso)
[![License: MIT](https://img.shields.io/badge/License-MIT-green.svg)](LICENSE)

**Author:** Pengcheng Zhou (Institute of Data and Information, Tsinghua Shenzhen International Graduate School, Tsinghua University, Shenzhen 518055, China; `zhoupc22@mails.tsinghua.edu.cn`)

This repository contains the complete mathematical proof, computational verification scripts, zero-axiom standalone Lean 4 formalization, and submission-ready English LaTeX manuscript resolving **Conjecture 2** of Xiaoye Ding, Xuewu Zuo, and Akbar Jahanbani (*"On the Triplet Sombor Index: Corrections and Extremal Results"*, *MATCH Communications in Mathematical and in Computer Chemistry*, Vol. 98, No. 1, pp. 457–476, 2027 / published online November 26, 2026, `doi:10.46793/match.98-1.46726`).

## Main Mathematical Result

For any finite simple graph $G = (V, E)$, let $\mathcal{T}(G)$ denote the family of $3$-element vertex subsets inducing a connected subgraph of $G$, and let
$$\mathrm{TSO}(G) = \sum_{\{u,v,w\} \in \mathcal{T}(G)} \sqrt{d_u^2 + d_v^2 + d_w^2}$$
be its **Triplet Sombor index**. We prove a sharpened two-stage resolution valid for all (not necessarily connected) triangle-free simple graphs of order $n \ge 3$:

1. **Theorem 1 (Degree-Refined Mantel–Sombor Bound):** For every triangle-free graph $G$ of order $n \ge 3$ and maximum degree $\Delta = \Delta(G) \ge 2$,
   $$\mathrm{TSO}(G) \le \mathrm{TSO}(K_{\Delta,\, n-\Delta}),$$
   with equality if and only if $G \cong K_{\Delta,\, n-\Delta}$ (and $\mathrm{TSO}(G) = 0$ when $\Delta \le 1$).
2. **Theorem 2 (Complete Bipartite Optimization):** For every $n \ge 3$ and $1 \le a \le n - 1$,
   $$\mathrm{TSO}(K_{a,\, n-a}) \le \mathrm{TSO}(K_{\lfloor n/2 \rfloor,\, \lceil n/2 \rceil}),$$
   with equality if and only if $a \in \{\lfloor n/2 \rfloor, \lceil n/2 \rceil\}$.
3. **Theorem 3 (Complete Resolution of Conjecture 2):** For every (not necessarily connected) triangle-free simple graph $G$ of order $n \ge 3$,
   $$\mathrm{TSO}(G) \le \mathrm{TSO}(K_{\lfloor n/2 \rfloor,\, \lceil n/2 \rceil}),$$
   with equality if and only if $G \cong K_{\lfloor n/2 \rfloor,\, \lceil n/2 \rceil}$.

## Repository Structure

- `lean_tso/` — Self-contained, zero-dependency **Lean 4 (`v4.36.0`)** formalization (`2,117` lines across 3 core modules; zero `sorry`, zero custom axioms):
  - `TripletSombor/NNReal.lean` (`810` lines) — First-principles construction of $\mathbb{R}_{\ge 0}$ via open upper Dedekind cuts of positive rationals with exact square root (`sqrt_sq : sqrt x * sqrt x = x`).
  - `TripletSombor/Graph.lean` (`690` lines) — Simple graphs on `Fin n`, vertex degrees, triangle-freeness, induced connected triples, `TSO`, complete bipartite graphs, graph isomorphism, isomorphism invariance, and exact wedge-sum decomposition.
  - `TripletSombor/Extremal.lean` (`617` lines) — Streamlined formal proofs of Theorems 1, 2, and 3 (`ding_zuo_jahanbani_conjecture_2`).
  - `TripletSombor.lean` — Top-level module and kernel axiom audit (`#print axioms`).
- `paper/` — Submission-ready English mathematical manuscript:
  - `main.tex` — LaTeX manuscript (`amsart` format; replace `\author{...}` with your author details before submission).
  - `fig_tso_extremal.pdf` — Publication vector figure.
  - `main.pdf` — Compiled PDF manuscript.
  - `arxiv_submission.zip` — Ready-to-upload arXiv source archive (`main.tex` + `fig_tso_extremal.pdf`).
- `scripts/` — Reproducible verification and figure-generation scripts:
  - `verify_conjecture2.py` — Exhaustive small-order verification and non-bipartite benchmark evaluations.
  - `generate_figure.py` — Generates `paper/fig_tso_extremal.pdf`.

## Verification Commands

```powershell
# 1. Verify the Lean 4 formalization (zero sorry, zero custom axioms)
cd lean_tso
lake build

# 2. Run Python exhaustive & benchmark checks
cd ..\scripts
python verify_conjecture2.py

# 3. Compile the LaTeX paper
cd ..\paper
pdflatex main.tex
pdflatex main.tex
```
