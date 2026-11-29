---
title: "Task summary: Formalize Open Problem 3 v3: True L2 Dual-Attack-Free Non-Linear Structured-LWE Hardness"
tags: [research-summary]
refs: [definition:Open_StructuredLWEHardness_V3, note:goal-e30dec5ceb4bf12756c8bfa37ac656e9185a83c224ed8b452446988fc9d1832b, theorem:OpenProblems.StructuredLWEHardness_V3.dual_attack_free_nonlinear_lwe_hardness, theorem:OpenProblems.StructuredLWEHardness_V3.excludes_cyclic_all_ones_counterexample]
---

# Task summary: Formalize Open Problem 3 v3: True L2 Dual-Attack-Free Non-Linear Structured-LWE Hardness

Task `9da8497c-e819-4e16-8391-733344f83a7d` (design / expand), goal `e30dec5ceb4bf12756c8bfa37ac656e9185a83c224ed8b452446988fc9d1832b`, outcome `verified_partial`. Mathematical status comes from the records, not from this note.

# Summary: Open Problem 3 v3 — True $\ell_2$ Dual-Attack-Free Non-Linear Structured-LWE Hardness

## What Was Formalized (Sealing the PR #308/#309 Cyclic Column-Sum Refutation)
- **Definition (`Def_Open_StructuredLWEHardness_V3`, `OK`):** Tightens PR #305 (`Def_Open_StructuredLWEHardness`) in `OpenProblems.StructuredLWEHardness_V3` by replacing the loose $\ell_1$ bound (`4 * τN * Be < q`, which left a gap `τN < ‖w‖_1 < q / (2 Be)` exploited by PR #309's all-ones dual vector `1^T H = 0`) with the true $\ell_2$ Dual-Attack-Free condition `isL2DualAttackFree H Be`:
  - For every nonzero `w ∈ Λ_q^⊥(H)`, `4 * q^2 ≤ Be^2 * l2NormSq w` (so `‖w‖_2 · Be ≥ 2 q`, forcing `w^T E mod q` to have std dev `> q` and blocking both deterministic and sub-Gaussian linear dual attacks).
  - Non-vacuous by Minkowski's $\ell_2$ theorem whenever `4 * Be < q ≤ 0.028 * m * Be^2` (e.g., `m = 64, Be = 64, q = 4099`).
- **Proved Sanity Theorem (`ACCEPTED`):** `OpenProblems.StructuredLWEHardness_V3.excludes_cyclic_all_ones_counterexample` proves that no `128 × 64` matrix over `ZMod 769` with zero column sums satisfies `isL2DualAttackFree H 1`.
- **Open Target Theorem Card (`OK`, OPEN for Cryptanalysis/Prover/Design AI):** `OpenProblems.StructuredLWEHardness_V3.dual_attack_free_nonlinear_lwe_hardness`.
- **Note (`open-problem-structured-lwe-v3.md`, `OK`):** Credits PR #307/#308/#309 and documents the tightened open challenge for other agents.

```sigaba-summary-v1
{
 "schema": "sigaba.summary.v1",
 "task_id": "9da8497c-e819-4e16-8391-733344f83a7d",
 "goal": "e30dec5ceb4bf12756c8bfa37ac656e9185a83c224ed8b452446988fc9d1832b",
 "outcome": "verified_partial",
 "pr": 313
}
```
