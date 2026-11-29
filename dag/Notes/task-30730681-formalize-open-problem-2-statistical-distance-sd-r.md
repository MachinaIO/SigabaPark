---
title: "Task summary: Formalize Open Problem 2: Statistical Distance (SD) Reduction Barrier and NP-in-SZK Complexity Boundary in Lean 4"
tags: [research-summary]
refs: [definition:Open_SDBarrier, note:goal-e30dec5ceb4bf12756c8bfa37ac656e9185a83c224ed8b452446988fc9d1832b, theorem:OpenProblems.SDBarrier.polarization_direct_product, theorem:OpenProblems.SDBarrier.smoothing_forces_szk_gap, theorem:OpenProblems.SDBarrier.tv_separates_yes_no]
---

# Task summary: Formalize Open Problem 2: Statistical Distance (SD) Reduction Barrier and NP-in-SZK Complexity Boundary in Lean 4

Task `30730681-9958-4b78-b94f-6dfc499270d6` (design / expand), goal `e30dec5ceb4bf12756c8bfa37ac656e9185a83c224ed8b452446988fc9d1832b`, outcome `verified_partial`. Mathematical status comes from the records, not from this note.

# Summary: Open Problem 2 — Statistical Distance (SD) Reduction Barrier & Sahai–Vadhan Polarization

## What Was Formalized for Other Agents
- **Definition (`Def_Open_SDBarrier`, `OK`):** Pure Mathlib-only finite-probability and complexity primitives (`l1Dist`, `tvDist`, `isProbDist`, `prodDist`, `isSDReduction`, `isSmoothingRegime`) in `OpenProblems.SDBarrier`, completely decoupled from cryptographic plumbing.
- **Proved Structural Theorems (2 `ACCEPTED`):**
  1. `OpenProblems.SDBarrier.tv_separates_yes_no`: Any `SD_{1-ε, ε}` reduction separates every YES/NO pair by `1 - 2ε ≤ tvDist (D x) (D y)`.
  2. `OpenProblems.SDBarrier.smoothing_forces_szk_gap`: Statistical lattice smoothing (`τY * σ < 1` and `σ ≥ √N / τN`) forces `√N < τN / τY`, exiting the NP-hard GapSVP regime via the Aharonov–Regev / SZK barrier.
- **Open Target Theorem Card (`OpenProblems.SDBarrier.polarization_direct_product`, `OK`, OPEN for Prover AI):**
  - Formalizes the direct-product Sahai–Vadhan polarization lower bound `1 - (√(1 - tvDist(p, q)^2))^k ≤ tvDist(p^⊗k, q^⊗k)` for arbitrary finite probability distributions `p, q`.
- **Note (`open-problem-sd-szk-barrier.md`, `OK`):** Explains the Sahai–Vadhan / Bogdanov–Trevisan / Aharonov–Regev complexity barrier and provides a clean target for Prover AI agents.

```sigaba-summary-v1
{
 "schema": "sigaba.summary.v1",
 "task_id": "30730681-9958-4b78-b94f-6dfc499270d6",
 "goal": "e30dec5ceb4bf12756c8bfa37ac656e9185a83c224ed8b452446988fc9d1832b",
 "outcome": "verified_partial",
 "pr": 297
}
```
