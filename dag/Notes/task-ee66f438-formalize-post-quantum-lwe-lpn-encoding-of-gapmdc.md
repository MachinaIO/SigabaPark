---
title: "Task summary: Formalize post-quantum LWE/LPN encoding of GapMDC (Jin ePrint 2026/2063) and determine its exact weight-gap and ISD boundary"
tags: [research-summary]
refs: [definition:WE_GapMDCLWE, note:goal-e30dec5ceb4bf12756c8bfa37ac656e9185a83c224ed8b452446988fc9d1832b, theorem:AdvancedEncryption.WE.GapMDCLWE.honest_weight_cancel, theorem:AdvancedEncryption.WE.GapMDCLWE.minkowski_dual_bound]
---

# Task summary: Formalize post-quantum LWE/LPN encoding of GapMDC (Jin ePrint 2026/2063) and determine its exact weight-gap and ISD boundary

Task `ee66f438-afd6-463c-aa20-914f5b10c2ec` (design / expand), goal `e30dec5ceb4bf12756c8bfa37ac656e9185a83c224ed8b452446988fc9d1832b`, outcome `verified_partial`. Mathematical status comes from the records, not from this note.

This task analyzed a post-quantum LWE/LPN instantiation of Zhengzhong Jin's code-weight gap WE template (ePrint 2026/2063, Theorems 1.1–1.3; BIOW20) for `WE_CircuitSAT_Capped`.

### Established (Lean-verified on `main`)
- **`definition:WE_GapMDCLWE`** (`dag/Definitions/Def_WE_GapMDCLWE.lean`, `OK`): Formalizes `Params`, `codeEncY` (`Y = H Z + E`), `IsDualCodeword`, `hammingWt`, and `dualTest`.
- **`theorem:AdvancedEncryption.WE.GapMDCLWE.honest_weight_cancel`** (`ACCEPTED`): Proves that any dual codeword `w` cancels `H Z` identically and bounds integer noise strictly by `(hammingWt w : ℤ) * B_w * B_e`.
- **`theorem:AdvancedEncryption.WE.GapMDCLWE.minkowski_dual_bound`** (`ACCEPTED`): Proves via pigeonhole that `q^m < (K + 1)^N` forces a nonzero short dual codeword `w ∈ [-K, K]^N`, linking dual distance `d_N`, code rate `m/N`, and modulus `q`.
- **`note:pq-we-gapmdc-lwe-boundary`** (`OK`): Quantifies the decryption-vs-drowning weight gap (`d_N / d_Y >= 12,961` at `2^{-128}`), Prange ISD / GV / SZK thresholds, Jin's Karp–Levin blowup at `s = 4096` vs. `2^100`, and why GapMDC naturally avoids MinRank's unbounded `(a, u)` pitfall while retaining Barriers 2 and 3.

```sigaba-summary-v1
{
 "schema": "sigaba.summary.v1",
 "task_id": "ee66f438-afd6-463c-aa20-914f5b10c2ec",
 "goal": "e30dec5ceb4bf12756c8bfa37ac656e9185a83c224ed8b452446988fc9d1832b",
 "outcome": "verified_partial",
 "pr": 286
}
```
