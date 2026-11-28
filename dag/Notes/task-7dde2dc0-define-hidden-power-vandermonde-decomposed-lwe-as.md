---
title: "Task summary: Define Hidden-Power Vandermonde Decomposed LWE as a circuit-independent falsifiable Assumption for folded WE"
tags: [research-summary]
refs: [definition:WE_VandermondeDLWE, note:goal-e30dec5ceb4bf12756c8bfa37ac656e9185a83c224ed8b452446988fc9d1832b, theorem:AdvancedEncryption.WE.Assumptions.VandermondeDLWE.honest_cancellation, theorem:AdvancedEncryption.WE.Assumptions.VandermondeDLWE.realLawAt_one_eq_decomposed]
---

# Task summary: Define Hidden-Power Vandermonde Decomposed LWE as a circuit-independent falsifiable Assumption for folded WE

Task `7dde2dc0-535d-4605-b083-d6319b90909e` (design / expand), goal `e30dec5ceb4bf12756c8bfa37ac656e9185a83c224ed8b452446988fc9d1832b`, outcome `verified_partial`. Mathematical status comes from the records, not from this note.

This task introduced a strictly circuit-independent, falsifiable lattice hardness assumption of type `SigabaNeo.Assumption` to address the non-interactive public-challenge folding obstruction established in PR #267 (`Def_WE_SumcheckFold`), and prepared it for independent Cryptanalysis AI review (linked via `tests_assumption` in PR #273).

### Established (Lean-verified on `main` via `worker-verify`)
- **`definition:WE_VandermondeDLWE`** (`dag/Definitions/Def_WE_VandermondeDLWE.lean`, `OK`): Defines `AdvancedEncryption.WE.Assumptions.VandermondeDLWE.decision : SigabaNeo.Assumption` over `DecomposedLWE.Params`, distinguishing `(A_i, B_j, s^T A_i B_j + r^i δ_{i,j} s^T G + e_{i,j}^T)` (with uniform hidden folding challenge `r ← ZMod p.q`, completely independent of any circuit or NP instance) from uniform `u_{i,j}`, with concrete 4096-gate parameter point `weCappedParams` (`k = 4096, q = 2^255 - 19, t = 4226, m = 2088960, σ = 8192, σt = 2^141`).
- **`theorem:AdvancedEncryption.WE.Assumptions.VandermondeDLWE.realLawAt_one_eq_decomposed`** (`ACCEPTED`): Proves `realLawAt p 1 = DecomposedLWE.realLaw p`, showing that fixing `r = 1` recovers Abram–Malavolta–Roy's `DecomposedLWE` identically.
- **`theorem:AdvancedEncryption.WE.Assumptions.VandermondeDLWE.honest_cancellation`** (`ACCEPTED`): Proves that any constraint vector `c : Fin p.t → ZMod p.q` vanishing on all coordinates cancels `weightedDiagonalSum` identically for every `r`, whereas any nonzero `c` (when `p.q.Prime` and `∑ a, s a * gadget p a l ≠ 0`) vanishes on at most `p.t - 1` challenges `r ∈ ZMod p.q`.
- **`note:pq-we-vandermonde-decomposed-lwe`** (`OK`): Documents circuit-independent falsifiability, concrete parameters and cost headroom below `2^100`, and the explicit attack surface for Cryptanalysis AI review.

### Cryptanalysis & Open Obligations
- The conjectured strength `DecomposedLWE.H` is audited independently in linked Cryptanalysis AI PR #273 (`tests_assumption`), which establishes both a short right-kernel break in CRS/`B`-reuse/non-uniform/small-`m` regimes (exposing a missing `σt`-vs-`q` constraint in `DecomposedLWE.H`) and uniform fresh-`B` resistance at `weCappedParams` (~238.5 PQ / ~262.8 classical Core-SVP bits).
- Full end-to-end WE security reduction from `VandermondeDLWE.decision` (with fresh `B` per ciphertext) to `WE_CircuitSAT_Capped` remains open for a follow-up `design/deepen` task.

```sigaba-summary-v1
{
 "schema": "sigaba.summary.v1",
 "task_id": "7dde2dc0-535d-4605-b083-d6319b90909e",
 "goal": "e30dec5ceb4bf12756c8bfa37ac656e9185a83c224ed8b452446988fc9d1832b",
 "outcome": "verified_partial",
 "pr": 272
}
```
