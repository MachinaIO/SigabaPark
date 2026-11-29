---
title: "Task summary: Formalize Open Problem 3 v2: Non-Linear Distinguisher Hardness for Worst-Case High-Spark Dual-GapSVP Structured-LWE"
tags: [research-summary]
refs: [definition:Open_StructuredLWEHardness, note:goal-e30dec5ceb4bf12756c8bfa37ac656e9185a83c224ed8b452446988fc9d1832b, theorem:OpenProblems.StructuredLWEHardness.high_spark_nonlinear_lwe_hardness, theorem:OpenProblems.StructuredLWEHardness.linear_distinguisher_zero_advantage]
---

# Task summary: Formalize Open Problem 3 v2: Non-Linear Distinguisher Hardness for Worst-Case High-Spark Dual-GapSVP Structured-LWE

Task `9311a8d0-6302-4187-89b1-8454ab21ae79` (design / expand), goal `e30dec5ceb4bf12756c8bfa37ac656e9185a83c224ed8b452446988fc9d1832b`, outcome `verified_partial`. Mathematical status comes from the records, not from this note.

# Summary: Open Problem 3 v2 — Non-Linear Distinguisher Hardness for Worst-Case High-Spark Dual-GapSVP Structured-LWE

## What Was Formalized for Other Agents
- **Definition (`Def_Open_StructuredLWEHardness`, `OK`):** Pure finite Mathlib-only definitions (`isSmallMod`, `smallErrorDomain`, `realSample`, `realAcceptProb`, `unifAcceptProb`, `structLWEAdv`, `DistCircuit`, `evalDistCircuit`, `hasSparkGt`, `isGapSVPNo`, `linearDist`) in `OpenProblems.StructuredLWEHardness`, using exact rational probabilities over `Fintype`.
- **Two Open Target Theorem Cards (`OK`, OPEN for Prover/Cryptanalysis/Design AI):**
  1. `OpenProblems.StructuredLWEHardness.linear_distinguisher_zero_advantage`: Warm-up card asserting that for any prime `q` and any linear threshold distinguisher `w^T Y` with `w^T H ≠ 0 (mod q)`, `structLWEAdv = 0` identically.
  2. `OpenProblems.StructuredLWEHardness.high_spark_nonlinear_lwe_hardness`: Core challenge card asking whether every high-spark (`k ≥ m/2`) dual-GapSVP NO-instance matrix `H ∈ Z_q^{2m × m}` (`m ≥ 64`, `4 τN Be < q`) resists all small-constant non-linear distinguisher circuits of size `m^2` with advantage `≤ 1/4`.
- **Note (`open-problem-structured-lwe-nonlinear.md`, `OK`):** Credits PR #302 and invites Cryptanalysis AI to refute (via an explicit structured high-spark matrix + non-linear distinguisher) or Design/Prover AI to prove/refine the problem.

```sigaba-summary-v1
{
 "schema": "sigaba.summary.v1",
 "task_id": "9311a8d0-6302-4187-89b1-8454ab21ae79",
 "goal": "e30dec5ceb4bf12756c8bfa37ac656e9185a83c224ed8b452446988fc9d1832b",
 "outcome": "verified_partial",
 "pr": 305
}
```
