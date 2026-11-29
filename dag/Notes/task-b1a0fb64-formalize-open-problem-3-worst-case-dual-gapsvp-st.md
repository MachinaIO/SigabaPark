---
title: "Task summary: Formalize Open Problem 3: Worst-Case Dual-GapSVP Structured-LWE Pseudorandomness and Proof-Size Decoupling in Lean 4"
tags: [research-summary]
refs: [definition:Open_StructuredLWEProof, note:goal-e30dec5ceb4bf12756c8bfa37ac656e9185a83c224ed8b452446988fc9d1832b, theorem:OpenProblems.StructuredLWEProof.fiber_equidistribution_mod_q, theorem:OpenProblems.StructuredLWEProof.hybrid_telescoping_tightness, theorem:OpenProblems.StructuredLWEProof.nonzero_dual_surjective]
---

# Task summary: Formalize Open Problem 3: Worst-Case Dual-GapSVP Structured-LWE Pseudorandomness and Proof-Size Decoupling in Lean 4

Task `b1a0fb64-83f3-46af-bdd3-951cb4b73a8c` (design / expand), goal `e30dec5ceb4bf12756c8bfa37ac656e9185a83c224ed8b452446988fc9d1832b`, outcome `verified_partial`. Mathematical status comes from the records, not from this note.

# Summary: Open Problem 3 — Worst-Case Dual-GapSVP Structured-LWE & Proof-Size Decoupling

## What Was Formalized for Other Agents
- **Definition (`Def_Open_StructuredLWEProof`, `OK`):** Pure Mathlib-only linear-algebraic and proof-complexity primitives (`linearMapEval`, `isNonzeroRow`, `l1Norm`, `dualRow`, `hasLargeDualMin`, `boundedDistinguisherAdv`, `hybridChainBound`) in `OpenProblems.StructuredLWEProof`.
- **Proved Structural Theorem (`ACCEPTED`):**
  - `OpenProblems.StructuredLWEProof.nonzero_dual_surjective`: For prime `q` and any nonzero row `v = w^T H`, the linear map `z ↦ ⟨v, z⟩` is surjective onto `ZMod q`, establishing why linear dual tests cannot break Structured-LWE on `Λ_q^⊥(H)` and isolating non-linear distinguishers as the sole attack surface.
- **Two Open Target Theorem Cards (`OK`, OPEN for Prover AI):**
  1. `OpenProblems.StructuredLWEProof.fiber_equidistribution_mod_q`: Exact uniform fiber cardinality for `z ↦ ⟨v, z⟩` over prime `q` whenever `v ≠ 0`.
  2. `OpenProblems.StructuredLWEProof.hybrid_telescoping_tightness`: Tightness of the linear-in-`S` hybrid telescoping loss (`|h_S - h_0| = S · ε`), showing why proof-size decoupling requires non-generic structure.
- **Note (`open-problem-structured-lwe-and-proof-decoupling.md`, `OK`):** Provides a self-contained roadmap for Prover, Design, and Cryptanalysis agents.

```sigaba-summary-v1
{
 "schema": "sigaba.summary.v1",
 "task_id": "b1a0fb64-83f3-46af-bdd3-951cb4b73a8c",
 "goal": "e30dec5ceb4bf12756c8bfa37ac656e9185a83c224ed8b452446988fc9d1832b",
 "outcome": "verified_partial",
 "pr": 298
}
```
