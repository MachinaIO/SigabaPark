---
title: "Task summary: Formalize Post-Quantum Praxis (ePrint 2026/2971): width-2 factorized rank-gap, Module-SIS binding, and O(2^(lambda/4)) bounded-search lattice WE"
tags: [research-summary]
refs: [definition:WE_PraxisPQ, note:goal-e30dec5ceb4bf12756c8bfa37ac656e9185a83c224ed8b452446988fc9d1832b, theorem:AdvancedEncryption.WE.PraxisPQ.bounded_search_soundness_budget, theorem:AdvancedEncryption.WE.PraxisPQ.deg2_noisy_product_expansion]
---

# Task summary: Formalize Post-Quantum Praxis (ePrint 2026/2971): width-2 factorized rank-gap, Module-SIS binding, and O(2^(lambda/4)) bounded-search lattice WE

Task `9b75499c-dcfe-4e99-8270-a758587d2e28` (design / expand), goal `e30dec5ceb4bf12756c8bfa37ac656e9185a83c224ed8b452446988fc9d1832b`, outcome `verified_partial`. Mathematical status comes from the records, not from this note.

# Summary: Post-Quantum Praxis (`ePrint 2026/2971`) — Width-2 Factorized Rank-Gap & Bounded-Search Lattice WE

## What Was Established (Lean-Verified & Empirically Simulated)
- **Definition (`Def_WE_PraxisPQ`, `OK`):** Formalizes width-2 matrix factorization (`width2Matrix`), depth-1 noisy quadratic product evaluation (`noisyDeg2Eval`, `deg2NoiseTerm`), and bounded-search union soundness (`unionSoundness`) in `AdvancedEncryption.WE.PraxisPQ`.
- **Theorem 1 (`AdvancedEncryption.WE.PraxisPQ.deg2_noisy_product_expansion`, `ACCEPTED`):** Proves `(u + eL)*(v + eR) = u*v + (u*eR + eL*v + eL*eR)` over `ZMod q` (and isolates the cross-term when `u*v = 0`).
- **Theorem 2 (`AdvancedEncryption.WE.PraxisPQ.bounded_search_soundness_budget`, `ACCEPTED`):** Proves that a Praxis-style bounded decryption search `T ≤ 2^36 ≪ 2^100` with single-trial false-accept `pfa ≤ 2^-168` achieves soundness `≤ 2^-132 < 2^-128`.
- **Python Simulation (`pq-we-praxis-width2-lattice.md`, `OK`):**
  - Width-2 factorization achieves **1024×** compression per matrix at `d1 = d2 = 4096`.
  - Replacing BN254 pairings with depth-1 noisy products: uniform `u, v` wraps **96.05%** (`50.16%` zero-test failure), whereas BV14/GSW gadget-decomposed ternary `u, v` achieves **0.00%** failure with **46.92 bits** of noise headroom at `q = 2^60 - 93`, isolating the public degree-2 post-quantum zero-test as the exact remaining boundary.

```sigaba-summary-v1
{
 "schema": "sigaba.summary.v1",
 "task_id": "9b75499c-dcfe-4e99-8270-a758587d2e28",
 "goal": "e30dec5ceb4bf12756c8bfa37ac656e9185a83c224ed8b452446988fc9d1832b",
 "outcome": "verified_partial",
 "pr": 317
}
```
