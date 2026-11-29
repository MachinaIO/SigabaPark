---
title: "Task summary: Formalize Kannan homogenization from 3-SAT L1-GapCVP to L1-GapSVP_2 toward PR #312 BoundedBasis"
tags: [research-summary]
refs: [definition:WE_L1Homogenize, note:goal-e30dec5ceb4bf12756c8bfa37ac656e9185a83c224ed8b452446988fc9d1832b, theorem:AdvancedEncryption.WE.L1Homogenize.kannan_factor2_obstruction, theorem:AdvancedEncryption.WE.L1Homogenize.kannan_no_homogenization, theorem:AdvancedEncryption.WE.L1Homogenize.kannan_yes_bound]
---

# Task summary: Formalize Kannan homogenization from 3-SAT L1-GapCVP to L1-GapSVP_2 toward PR #312 BoundedBasis

Task `0c209d9b-1b6b-4e86-b72e-233a4cdbeaa6` (design / deepen), goal `e30dec5ceb4bf12756c8bfa37ac656e9185a83c224ed8b452446988fc9d1832b`, outcome `verified_partial`. Mathematical status comes from the records, not from this note.

# Summary: Kannan $\ell_1$ Homogenization (`3-SAT → L1-GapCVP → L1-GapSVP_2`) Toward PR #312 `BoundedBasis`

## What Was Established (Lean-Verified & Empirically Demonstrated)
- **Definition (`Def_WE_L1Homogenize`, `OK`):** Formalizes integer-lattice `l1Norm`, `isNonzeroVec`, and exact Kannan embedding `kannanEval B t w z k = ‖B z - k t‖_1 + |k| w` in `AdvancedEncryption.WE.L1Homogenize`.
- **Theorem 1 (`AdvancedEncryption.WE.L1Homogenize.kannan_yes_bound`, `ACCEPTED`):** Any CVP witness `z` with `‖B z - t‖_1 ≤ r` yields `kannanEval B t w z 1 ≤ r + w`.
- **Theorem 2 (`AdvancedEncryption.WE.L1Homogenize.kannan_no_homogenization`, `ACCEPTED`):** If `λ_1(B) ≥ D`, all `k = ±1` CVP distances `≥ D`, and `2 w ≥ D`, then every nonzero `(z, k)` satisfies `kannanEval B t w z k ≥ D`.
- **Theorem 3 (`AdvancedEncryption.WE.L1Homogenize.kannan_factor2_obstruction`, `ACCEPTED`):** Proves `D ≤ 2 w → ¬ (2 * (r + w) < D)`, isolating the exact arithmetic obstruction against naive Kannan homogenization for PR #312's factor-2 `BoundedBasis` contract.
- **Concrete Breakthrough Construction (`pq-we-kannan-l1-homogenization.md`, `OK`):**
  - Naive binary modulus (`p = 2`) with `w = D/2` caps at Gap `1.556 < 2` (and collapses to `1.000–1.077` at `w = D/6`).
  - Replacing `p = 2` with **multi-multiple protected prime modulus `p = 7`** (residue pattern `(1, 2, 3) mod 7`) and `w = ⌊D/6⌋` achieves **Gap = `4.42–4.67` (`2 * (r + w) < D`)** across `n = 4, 6, 8` (`NO_min ≥ 112 > D = 104` for all multiples `k = 0..8` on `3SAT-n8-c12-UNSAT`), giving a concrete multi-multiple route to close PR #312 / PR #304!

```sigaba-summary-v1
{
 "schema": "sigaba.summary.v1",
 "task_id": "0c209d9b-1b6b-4e86-b72e-233a4cdbeaa6",
 "goal": "e30dec5ceb4bf12756c8bfa37ac656e9185a83c224ed8b452446988fc9d1832b",
 "outcome": "verified_partial",
 "pr": 319
}
```
