# Sector 123 K3 Geometry, Elliptic Segre Factorization on LMFDB 170.b1, and Unconditional Brauer Obstruction (Pure Lean 4 + Blind Audit)

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25773285.svg)](https://doi.org/10.5281/zenodo.25773285)
[![Lean 4](https://img.shields.io/badge/Lean%204-Pure%20Kernel%20(74%2F74)-00695C.svg)](#pure-lean-4-verification-suite)
[![Zero sorryAx](https://img.shields.io/badge/sorryAx-0-brightgreen.svg)](#how-to-verify-or-attempt-to-refute)
[![License: MIT](https://img.shields.io/badge/Code%20License-MIT-blue.svg)](LICENSE)
[![License: CC BY 4.0](https://img.shields.io/badge/Paper%20License-CC%20BY%204.0-lightgrey.svg)](https://creativecommons.org/licenses/by/4.0/)

**Author:** Carlos Alberto Costa (*Independent Research*) — `carlos.costa.research@proton.me`  
**Zenodo Preprint & Permanent Archive:** [https://doi.org/10.5281/zenodo.25773285](https://doi.org/10.5281/zenodo.25773285)  
**AI Transparency:** Symbolic derivations, conjectural reductions, and standalone Pure Lean 4 proof scripts were produced through human-directed collaboration with **Gemini 4 Neon** under a strict blind-verification protocol.

---

## Overview & Open Invitation to Refute

This repository contains the complete, reproducible verification suite accompanying the 26-page preprint:

> **Machine-Checked K3 Geometry, Elliptic Segre Factorization on LMFDB 170.b1, and an Unconditional Brauer Obstruction in Sector 123 of the Non-Planar Massive Double-Box**

Building directly upon and crediting the recent full two-variable $\varepsilon$-factorized construction of **I. Bree, D. Melnichenko, and S. Weinzierl** (`arXiv:2612.37484`), this work dissects the six-propagator K3 maximal-cut sector (**Sector 123**, 8 master integrals) directly from the 3-ISP Baikov Gram determinant $P_{\mathrm{full}}$ without black-box Laporta reduction.

**Zero-trust policy:** No claim in this repository rests on AI authority or floating-point heuristics. Every algebraic, arithmetic, and quadratic-form result is backed by two orthogonal pipelines:
1. **Track A (Blind Symbolic/Modular Audit):** First-principles `SymPy`/`Fractions` notebooks starting strictly from the 6 physical propagators, printing raw outputs and validating out-of-sample on fresh large primes ($D_f = 5$, $p = 2^{89}-1$).
2. **Track B (Pure Lean 4 Kernel Audit):** **74 kernel-checked theorems** across 3 standalone `.lean` files with **zero `Mathlib` imports**, **zero `sorryAx`**, and **zero `Lean.ofReduceBool`**.

We explicitly invite theoretical physicists, arithmetic geometers, and formal-verification researchers to run the code (< 6 minutes on standard hardware), audit `#print axioms`, cross-check against numerical multi-loop tools (`AMFlow`, `DiffExp`, `pySecDec`, `Kira`), and open an Issue or email any discrepancy or refutation.

---

## Main Results (7 Theorems, 74 Lean 4 Proofs)

| Area | Key Result | Verification |
| :--- | :--- | :--- |
| **3-ISP $\to$ K3 Bridge & Global $8 = 7 \oplus 1$** | Exact identity $\mathrm{Disc}_{y_3}(P_{\mathrm{full}}) = 4 P_{k_1 p} Q_+ Q_-$ over $\mathbb{Q}(\sqrt{s}, m)$; exact kinematic isomorphism with Eq. (6) of `arXiv:2612.37484`; 3 explicit integer polynomial vector fields $F^{(s)}, F^{(m^2)}, F^{(t)}$ + Euler syzygy certifying $J_{\mathrm{1D}} \propto [t(-u)m^6]^{-\varepsilon}$ globally for all $\varepsilon$. | `Part1` (22 Lean thms) + Blind Colab Part 1 |
| **$90^\circ$ Symmetric Slice ($t = u = -s/2$)** | Exact $\mathbb{Z}_2$-equivariant split $8 = 5_+ \oplus 2_- \oplus 1_-$. The $2_-$ quotient reduces identically to ${}_2F_1\!\left(\frac{3\varepsilon}{2}, \frac{3\varepsilon+1}{2}; 1+\varepsilon; 8x\right)$ (elementary at $D=4$). The $5_+$ block yields primitive Picard–Fuchs operators $L_4(x)$ and $L_5(x;\varepsilon)$ with $L_5(x;0) = Q_1 \circ L_4(x)$. | `Part2` (32 Lean thms) + Blind Colab Part 2 |
| **$\mathrm{O}(2,2)$ Metric & Twisted Duality $I_5$** | Exact $4\times 4$ K3 metric $I_4(x)$ ($\rho=18$) with Hodge–Riemann relations and Sylvester inertia $(2,2) \to (1,3)$ across $x = \frac{1}{8}$; exact $5\times 5$ Hermitian twisted Poincaré lift $I_5(x;\varepsilon)$ whose $1/\varepsilon^2$ pole collapses identically to $I_4(x)$ via the Schur complement as $\varepsilon \to 0$. | `Part3` + Blind Colab Part 3A |
| **Hodge Star, `LMFDB 170.b1`, Segre Split & Torus Schrödinger** | Covariantly constant $6\times 6$ Hodge star $\star_I$ identifies $E_{\mathrm{disc}} = \text{LMFDB }\mathbf{170.b1}$ (`[1,-6,1,23,6]`, $N=170$, rank 1). Explicit Segre split $4_+ = 2 \otimes 2$ over $\mathbb{Q}(\mathbf{170.b1})$ collapses to a pure Schrödinger equation $\psi''(z) + U(x,Y)\psi(z) = 0$ on $\mathbb{C}/\Lambda_{170.\mathrm{b1}}$ with only 3 poles ($O, P_-, Q_-$), obeying the exact Mordell–Weil law $P_- = 4 Q_-$. Frobenius product matches $\varpi_0^{\mathrm{K3}}(t)$ to $t^{10}$ with $\mathbb{Z}[\frac{1}{2}]$-integrality through $s^{16}$. | `Part3` + Blind Colab Part 3A |
| **Global $\mathrm{O}(2,3)$ Core ($\rho=17$) & Brauer Wall** | On the generic fiber $t=2, m^2=1$, $I_{5,\mathrm{norm}}(s;2)$ defines the smooth genus-2 curve $C_2: Y^2 = s\mathcal{L}_5(s,2,1)$. At $(s,t)=(1,2)$, $Y^2 = +21632 > 0$ while an explicit integer Sylvester congruence proves signature $(1,4)$ (Witt index $1 < 2$), establishing $[\mathcal{B}] \neq 0 \in \mathrm{Br}_2(\mathbb{R}(C_2)) \hookrightarrow \mathrm{Br}_2(\mathbb{Q}(C_2))$ and ruling out any rational $\mathrm{Spin}(2,3) \cong \mathrm{Sp}(4)$ lift over $\mathbb{Q}(s,t,Y)$. | `Part3` (20 Lean thms total) + Blind Colab Part 3B |

---

## Repository Structure

```text
├── lean/
│   ├── Sector123_Part1_Global3ISP_K3.lean       # 22 standalone Pure Lean 4 theorems
│   ├── Sector123_Part2_Slice90_Operators.lean   # 32 standalone Pure Lean 4 theorems
│   └── Sector123_Part3_K3_170b1_Brauer.lean     # 20 standalone Pure Lean 4 theorems
├── notebooks/
│   ├── Sector123_K3_Blind_Audit_Proofs.ipynb    # Blind first-principles SymPy/Fractions audit
│   └── Sector123_K3_Blind_Audit_Colab.pdf       # Full Colab execution transcript (PDF)
├── paper/
│   ├── Sector123_K3_Preprint_FINAL.pdf          # 26-page preprint (Zenodo archival copy)
│   └── Sector123_arXiv_Source_FINAL.zip         # Complete LaTeX source + vector figures
├── CITATION.cff
└── LICENSE
