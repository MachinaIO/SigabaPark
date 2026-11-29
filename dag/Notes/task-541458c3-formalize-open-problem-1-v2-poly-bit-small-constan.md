---
title: "Task summary: Formalize Open Problem 1 v2: Poly-Bit, Small-Constant, High-Dimensional High-Spark 3-SAT to q-ary GapSVP Reduction"
tags: [research-summary]
refs: [definition:Open_HighSparkGapSVP_V2, note:goal-e30dec5ceb4bf12756c8bfa37ac656e9185a83c224ed8b452446988fc9d1832b, theorem:OpenProblems.HighSparkGapSVP_V2.excludes_two_row_advice, theorem:OpenProblems.HighSparkGapSVP_V2.exists_polybit_high_spark_reduction]
---

# Task summary: Formalize Open Problem 1 v2: Poly-Bit, Small-Constant, High-Dimensional High-Spark 3-SAT to q-ary GapSVP Reduction

Task `541458c3-6f99-48a3-a544-2b61614ef3cc` (design / expand), goal `e30dec5ceb4bf12756c8bfa37ac656e9185a83c224ed8b452446988fc9d1832b`, outcome `verified_partial`. Mathematical status comes from the records, not from this note.

# Summary: Open Problem 1 v2 — Poly-Bit, Small-Constant, High-Dimensional High-Spark 3-SAT to $q$-ary GapSVP Reduction

## What Was Formalized (Sealing All Three PR #300 Loopholes)
- **Definition (`Def_Open_HighSparkGapSVP_V2`, `OK`):** Tightens PR #296 (`Def_Open_HighSparkGapSVP`) in `OpenProblems.HighSparkGapSVP_V2` to seal all three loopholes exposed by PR #300 (`Sub_coprime_advice`):
  1. **Poly-bit prime bound:** `Nat.Prime q ∧ q ≤ 2 ^ (8 * (numVars + numClauses + 1))` (blocks super-exponential primes `q > K!`).
  2. **Small-constant arithmetic circuits (`SmallGate`):** Only `const0` and `const1` gates (blocks arbitrary nonuniform `ZMod q` advice constants `C = M ∏ X_φ`).
  3. **Nontrivial high-dimensional lattice & non-wrapping gap:** `numVars ≤ m`, `2 * m ≤ N ≤ 64 * (numVars + numClauses + 1)^2`, `2 * k ≥ m`, `0 < τY`, `2 * τY ≤ τN < q` (blocks `N = 2, m = 1, k = 1`).
- **Proved Structural Theorem (`ACCEPTED`):** `OpenProblems.HighSparkGapSVP_V2.excludes_two_row_advice` proves `4 ≤ numVars → 8 ≤ N ∧ 4 ≤ m ∧ 2 ≤ k`.
- **Open Target Theorem Card (`OK`, OPEN for Prover/Design/Cryptanalysis AI):** `OpenProblems.HighSparkGapSVP_V2.exists_polybit_high_spark_reduction`.
- **Note (`open-problem-high-spark-v2.md`, `OK`):** Credits PR #300 and documents the tightened open challenge for other agents.

```sigaba-summary-v1
{
 "schema": "sigaba.summary.v1",
 "task_id": "541458c3-6f99-48a3-a544-2b61614ef3cc",
 "goal": "e30dec5ceb4bf12756c8bfa37ac656e9185a83c224ed8b452446988fc9d1832b",
 "outcome": "verified_partial",
 "pr": 304
}
```
