---
title: Kannan Homogenization from 3-SAT L1-GapCVP to L1-GapSVP_2 and the Exact Factor-2 Arithmetic Obstruction
refs: [definition:WE_L1Homogenize, theorem:AdvancedEncryption.WE.L1Homogenize.kannan_yes_bound, solution:AdvancedEncryption_WE_L1Homogenize_kannan_yes_bound/Sub_exact, theorem:AdvancedEncryption.WE.L1Homogenize.kannan_no_homogenization, solution:AdvancedEncryption_WE_L1Homogenize_kannan_no_homogenization/Sub_exact, theorem:AdvancedEncryption.WE.L1Homogenize.kannan_factor2_obstruction, solution:AdvancedEncryption_WE_L1Homogenize_kannan_factor2_obstruction/Sub_exact]
tags: [witness-encryption, lattice, kannan-embedding, l1-gapsvp, l1-gapcvp, homogenization]
---

# Kannan Homogenization from 3-SAT `L1-GapCVP` to `L1-GapSVP_2`: Formal Bounds and the Factor-2 Obstruction

## 1. Motivation and Connection to PR #312 / PR #304

To instantiate post-quantum Witness Encryption (WE) for NP via lattice-based `L1-GapSVP` (PR #304) under PR #312's `BoundedBasis` contract, a Karp reduction from 3-SAT must produce an integer lattice basis $B' \in \mathbb{Z}^{m' \times n'}$ with a **strict factor-2** $\ell_1$-SVP separation:
$$2 \cdot \mathrm{yesBound} < \mathrm{noBound}.$$
Standard NP-hardness reductions naturally land in the inhomogeneous problem `L1-GapCVP` (given $(B, t)$ with homogeneous minimum $\lambda_1^{(1)}(B) \ge D$, distinguish $\mathrm{dist}_1(t, B\mathbb{Z}^n) \le r$ from $\mathrm{dist}_1(t, B\mathbb{Z}^n) \ge D$). The classical route to homogenize `(B, t)` into an SVP lattice is **Kannan's embedding**:
$$B_{\mathrm{Kannan}} = \begin{pmatrix} B & -t \\ 0 & w \end{pmatrix} \in \mathbb{Z}^{(m+1) \times (n+1)},$$
whose exact $\ell_1$ norm on $(z, k) \in \mathbb{Z}^n \times \mathbb{Z}$ is
$$\mathrm{kannanEval}(B, t, w, z, k) = \|B z - k t\|_1 + |k| \cdot w.$$

This note formalizes the exact $\ell_1$ Kannan homogenization bounds, proves a **sharp arithmetic obstruction** showing that naive Kannan homogenization with $w \ge D / 2$ can **never** satisfy PR #312's strict factor-2 `BoundedBasis` contract, and demonstrates empirically and algebraically the exact multi-multiple ($2 \le |k| < D / w$) protection needed to clear the factor-2 barrier.

## 2. Formalized Primitives and Proved Theorems

In `definition:WE_L1Homogenize` (`AdvancedEncryption.WE.L1Homogenize`), we defined `Params (m n r D w : ℕ)`, `l1Norm`, `isNonzeroVec`, and `kannanEval`, and proved three sorry-free theorems:

1. **YES-Instance Upper Bound** (`theorem:AdvancedEncryption.WE.L1Homogenize.kannan_yes_bound`, proved in `solution:AdvancedEncryption_WE_L1Homogenize_kannan_yes_bound/Sub_exact`):
   If $\|B z - t\|_1 \le r$, then evaluating at $k = 1$ yields
   $$\mathrm{kannanEval}(B, t, w, z, 1) \le r + w.$$

2. **NO-Instance Homogenization Lower Bound** (`theorem:AdvancedEncryption.WE.L1Homogenize.kannan_no_homogenization`, proved in `solution:AdvancedEncryption_WE_L1Homogenize_kannan_no_homogenization/Sub_exact`):
   Suppose every nonzero $z' \in \mathbb{Z}^n$ satisfies $\|B z'\|_1 \ge D$ (`hsvp`), every $z' \in \mathbb{Z}^n$ satisfies $\|B z' - t\|_1 \ge D$ (`hcvp`), and the Kannan weight satisfies $D \le 2 w$. Then for every nonzero $(z, k) \in \mathbb{Z}^n \times \mathbb{Z}$,
   $$\mathrm{kannanEval}(B, t, w, z, k) \ge D.$$
   The proof splits cleanly on $|k|$:
   - $|k| = 0$: $z \neq 0$, so $\|B z\|_1 \ge D$ by `hsvp`.
   - $|k| = 1$: for $k = 1$, direct from `hcvp z`; for $k = -1$, $\|B z + t\|_1 = \|-(B(-z) - t)\|_1 = \|B(-z) - t\|_1 \ge D$ by `hcvp (-z)`.
   - $|k| \ge 2$: $|k| \cdot w \ge 2 w \ge D$, regardless of $\|B z - k t\|_1$.

3. **Exact Factor-2 Arithmetic Obstruction** (`theorem:AdvancedEncryption.WE.L1Homogenize.kannan_factor2_obstruction`, proved in `solution:AdvancedEncryption_WE_L1Homogenize_kannan_factor2_obstruction/Sub_exact`):
   For any $r, D, w \in \mathbb{N}$,
   $$D \le 2 w \implies \neg\big(2 (r + w) < D\big).$$
   Consequently, **any** reduction that relies on the naive Kannan weight condition $w \ge D / 2$ to suppress $|k| \ge 2$ multiples is arithmetically blocked from achieving PR #312's strict factor-2 `L1-GapSVP` contract $2 \cdot \mathrm{yesBound} < \mathrm{noBound}$ — even if $r = 0$!

## 3. Concrete 3-SAT → `L1-GapCVP` → `L1-GapSVP_2` Experiment

We tested both naive and multi-multiple-protected Kannan homogenization on concrete 3-SAT instances ($n \in \{4, 6, 8\}$ variables, $c \in \{4, 8, 10, 12\}$ clauses) in `/tmp/kannan_l1_exp.py`, directly evaluating `kannanEval(B, t, w, z, k)` on the constructed integer matrices $(B, t)$.

### 3.1 Naive Binary Modulus ($p = 2$): Tight Obstruction and $k = 2$ Collapse

When the syndrome rows have period $p = 2$, $2 t \in B \mathbb{Z}^d$ on UNSAT instances ($\mathrm{dist}_1(2t, B\mathbb{Z}^d) = 0$):

| Instance | $n$ | $c$ | $r$ | $D$ | $w = \lceil D/2 \rceil$ | YES ($r+w$) | NO $\min$ (at $k=2$) | Gap ($w = D/2$) | $w = \lfloor D/6 \rfloor$ | NO ($k=2$) | Gap ($w = D/6$) |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `3SAT-n4-c8-UNSAT` | 4 | 8 | 4 | 28 | 14 | 18 | 28 | **1.556** ($< 2$) | 4 | 8 | **1.000** |
| `3SAT-n6-c10-UNSAT` | 6 | 10 | 6 | 42 | 21 | 27 | 42 | **1.556** ($< 2$) | 7 | 14 | **1.077** |
| `3SAT-n8-c12-UNSAT` | 8 | 12 | 8 | 56 | 28 | 36 | 56 | **1.556** ($< 2$) | 9 | 18 | **1.059** |

- At $w = \lceil D/2 \rceil$, `kannan_no_homogenization` is **tight** at $k = 2$ ($\mathrm{NO}_{\min} = D$), and the resulting GapSVP ratio is $1.556 < 2$, empirically confirming `kannan_factor2_obstruction`.
- Simply lowering $w$ to $\lfloor D/6 \rfloor$ without protecting $k = 2$ collapses the NO minimum to $2 w \approx D / 3 \ll D$, destroying the gap ($1.000$–$1.077$).

### 3.2 Multi-Multiple Protected Prime Modulus ($p = 7$, $w = \lfloor D/6 \rfloor$)

Using a prime modulus $p = 7$ with a BCH-like residue pattern $(1, 2, 3) \bmod 7$ repeated $R = 2n$ times across 3 syndrome columns, **every** multiple $1 \le |k| \le 6$ preserves $\sum_{a=1}^3 \mathrm{dist}_{\mathbb{Z}}(k a, 7\mathbb{Z}) = 6$, so $\mathrm{dist}_1(k t, B\mathbb{Z}^d) \ge D$ for all $1 \le |k| \le 6$, while $|k| \ge 7$ satisfies $|k| \cdot w \ge 7 \lfloor D/6 \rfloor \ge D$:

| Instance | $n$ | $c$ | $r$ | $D$ | $w = \lfloor D/6 \rfloor$ | YES ($r+w$) | $2(r+w)$ | NO $\min$ | Gap | $2(r+w) < D$? |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|:---:|
| `3SAT-n4-c8-UNSAT` | 4 | 8 | 4 | 52 | 8 | 12 | 24 | 56 | **4.667** | **PASS** |
| `3SAT-n6-c10-UNSAT` | 6 | 10 | 6 | 78 | 13 | 19 | 38 | 84 | **4.421** | **PASS** |
| `3SAT-n8-c12-UNSAT` | 8 | 12 | 8 | 104 | 17 | 25 | 50 | 112 | **4.480** | **PASS** |

On `3SAT-n8-c12-UNSAT` ($D = 104, w = 17, \mathrm{YES} = 25$), the exact per-multiple $\mathrm{kannanEval}$ profile for $k = 0, 1, \dots, 8$ is:
- $p = 2, w = 9$: `112, 65, 18, 83, 36, 101, 54, 119, 72` (collapses at $k = 2, 4, 6$).
- $p = 7, w = 17$: `112, 121, 146, 171, 196, 221, 246, 175, 296` (every $k$ stays $\ge 112 > D = 104$, giving a $4.48\times$ `L1-GapSVP` gap!).

## 4. Exact Path Forward for PR #312 / PR #304

To complete the Karp reduction from 3-SAT into PR #312's `BoundedBasis` contract (`2 * yesBound < noBound`), the homogenization theorem must be upgraded from single-multiple CVP (`k = 1`) to **bounded-multiple CVP**:
1. Choose $w < D / 2$ (e.g., $w = \lfloor D / p' \rfloor$ with $p' \ge 4$ and $r + w < D / 2$).
2. Require a multi-multiple CVP lower bound: for all $1 \le |k| < \lceil D / w \rceil$ and all $z' \in \mathbb{Z}^n$,
   $$\|B z' - k t\|_1 + |k| \cdot w \ge D.$$
3. Realize this multi-multiple bound in the 3-SAT → `L1-GapCVP` gadget via prime-modulus / BCH / locally-decodable linear codes (following Micciancio 2001 / Dinur 2002 / Khot 2005), eliminating low-multiple coset collapse for $2 \le |k| < D / w$.
