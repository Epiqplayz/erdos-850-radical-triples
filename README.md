# Project OMEGA-850: Structural Obstructions, Exact Heavy-Element Certificates, and Lean 4 Formalization for Erdős Problem #850

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24641496.svg)](https://doi.org/10.5281/zenodo.24641496)

**Author:** Nawaf Mujtaba  
**Status of Erdős Problem #850:** **OPEN** (https://www.erdosproblems.com/850).  
This repository preserves all independently verified unconditional theorems, exact computational certificates, and machine-checked Lean 4 formalizations produced during Rounds 1–3 of Project OMEGA-850 (44 AI investigations audited; all refuted/erroneous claims stripped).

## Headline Verified Results

1. **Unconditional Structural & Exclusion Theorems (`paper/` & `docs/`):**
   - **Prime-Power & Pure-Power Shift Exclusions:** $\omega(x+i) = \omega(y+i) \ge 2$ for $i \in \{0,1,2\}$ ($\omega(R(y)) \ge 5$ even / $6$ odd), and $y+i_0 \ne (x+i_0)^m$ for any $m \ge 2$.
   - **Fourth-Power-Free & 64-Free Exclusions:** Standalone $E_{\mathrm{term}}(y) \le 3 \implies R(y) \ge y$ unconditionally; no #850 solution has odd $v_p(y+i) \le 3$ and $v_2(y+i) \le 5$; cube-excess bound $k^3 < \gamma(y) Q_3(y)$ with $Q_3(y) \notin \{1,2,4\}$; general-$E$ ladder $k^3 M^2 \prod \delta_i < \gamma P^{E-3}$.
   - **Exact Heavy-Element Trichotomy & Sharpness:** $2q(m)^3 > m(m-1)$ forces $p^4 \mid m$, $m = c^3$, or $m = 4d^3$ (sharp via infinite family $m = 4d^3$ for odd squarefree $d$).
   - **$k = 1$ Obstructions:** No odd-powerful $y$-triple at $k=1$ ($M \ge 3$); shift-vector annihilation for Bézout linear combinations; exclusions for $M > 1$ subcases.
   - **Sharpened Multiplier Separation:** $d/g_0, d/g_2 \ge 105/210$; $d/g_1 \ge 1155$ (odd); and **$d/g_1 \ge 210$ (even)** unconditionally via Størmer–Lehmer.
   - **All-Squarefree $x$-Triples:** Forces $x \equiv 1 \pmod 4$, effective finiteness per fixed $k$ via genus-1 quartic, and **$k \ge 276$ unconditionally** (only $k \in \{276, 280, 442\}$ survive below $500$).

2. **Exact Reproducible Computational Certificates (`code/` & `certificates/`):**
   - $R(y) \ge y$ (zero #850 solutions) for $1 \le y \le 10^{14}$ (`omega850_heavy_cert.cpp` & `erdos850_cert2.cpp`; extended to $10^{15}$ in Round 2).
   - $R(y) \ge 3y$ for $1 \le y \le 10^{13}$.
   - $R(y) \ge 10y$ for $49 \le y \le 10^{14}$ (exact defect set $\{1,2,4,6,7,8,16,48\}$).
   - Exact modular power-residue & multiplicative-order certificates for all-squarefree $x$-triples ($k < 181$).

3. **Machine-Checked Lean 4 + Mathlib v4.36.0 Formalization (`lean/`):**
   - 89+ compiled declarations across `Basic.lean`, `Round2.lean` (55 theorems), and `Frontier1.lean` (21 theorems) — zero `sorry`, zero `admit`, zero `native_decide` in `Round2.lean` and `Frontier1.lean`, standard axioms only (`[propext, Classical.choice, Quot.sound]`).

## Repository Layout
- `paper/` — Standalone publication-ready paper (`erdos850_omega_paper.pdf` and `erdos850_omega_paper.tex`) alongside all preserved Markdown research notes and proofs.
- `data/` — Machine-readable JSON discovery ledger (`OMEGA850_Master_Discovery_Ledger_R1_R3.json`).
- `code/` — Exact C++17, C11, and Python/SymPy certificate engines and cross-validators.
- `certificates/` — Verbatim execution logs and modular certificate outputs.
- `lean/` — Lean 4.36.0 + Mathlib v4.36.0 project (`Omega850`) + pure-core `Erdos850_pure_core.lean`.
- `docs/` — Round 1, Round 2, and Round 3 forensic audits and strategic Go/No-Go report.
- `MANIFEST.sha256` — SHA-256 integrity manifest for every file in the repository.

## Quick Reproduction
```bash
g++ -O3 -std=c++17 -march=native -Wall -Wextra -pthread code/omega850_heavy_cert.cpp -o omega850_heavy_cert
./omega850_heavy_cert 100000000000000 1 2   # R(y) >= y for 1 <= y <= 10^14 (~35s on 2 cores)
python3 code/t11_candidate_modular_certificate.py
python3 code/omega850_order_checks.py
```
