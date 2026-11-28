---
title: "Task summary: Formalize GapSVP-to-LWE gadget-trapdoor WE (arXiv:2604.01451 + ePrint 2026/2927) and analyze B-noise pseudorandomness"
tags: [research-summary]
refs: [definition:WE_GapSVPTrapdoor, note:goal-e30dec5ceb4bf12756c8bfa37ac656e9185a83c224ed8b452446988fc9d1832b, theorem:AdvancedEncryption.WE.GapSVPTrapdoor.honest_cancel, theorem:AdvancedEncryption.WE.GapSVPTrapdoor.public_R_witnessless_break]
---

# Task summary: Formalize GapSVP-to-LWE gadget-trapdoor WE (arXiv:2604.01451 + ePrint 2026/2927) and analyze B-noise pseudorandomness

Task `44072ec1-7a4c-4252-b9ed-df7fd367c1f8` (design / expand), goal `e30dec5ceb4bf12756c8bfa37ac656e9185a83c224ed8b452446988fc9d1832b`, outcome `verified_partial`. Mathematical status comes from the records, not from this note.

This task formalized and analyzed the GapSVP (`arXiv:2604.01451`) + gadget-trapdoor LWE (`ePrint 2026/2927`) witness encryption architecture and characterized the exact `B`-noise pseudorandomness boundary.

### Established (Lean-verified on `main`)
- **`definition:WE_GapSVPTrapdoor`** (`dag/Definitions/Def_WE_GapSVPTrapdoor.lean`, `OK`): Formalizes `Params`, `ct1` (`S_aug * A + B^T * E`), `ct2` (`S0 * U + E' + mu`), `decResidual`, and `witnesslessAttack`.
- **`theorem:AdvancedEncryption.WE.GapSVPTrapdoor.honest_cancel`** (`ACCEPTED`): Proves that under `A * R = G`, `G * GinvU = U`, and `V^T * S_aug = S0`, `decResidual` cancels `S0 * U` identically and equals `mu + E' - (B * V)^T * E * R * GinvU`.
- **`theorem:AdvancedEncryption.WE.GapSVPTrapdoor.public_R_witnessless_break`** (`ACCEPTED`): Proves that with public `R` (`A * R = G`), if `C1_plain = S0 * A + E_small` has small error before applying `V`, `witnesslessAttack` recovers `mu` without any witness `V`.
- **`note:pq-we-gapsvp-trapdoor-boundary`** (`OK`): Reports Python experiments confirming exact decryption, noise amplification vs. `q/4`, and a concrete dual-lattice Fourier distinguisher on `B^T * E mod q` (bias `0.9998` vs `0.0317` on a `d=6` NO-instance with `λ_1 = 80`, and `0.0411` vs `1.0000` on two bases with identical `λ_1 = 10` but different `λ_1(L^*)`), establishing that smoothing depends on `L(B)^*` rather than `λ_1(L(B))` alone (Barriers 2 & 3).

```sigaba-summary-v1
{
 "schema": "sigaba.summary.v1",
 "task_id": "44072ec1-7a4c-4252-b9ed-df7fd367c1f8",
 "goal": "e30dec5ceb4bf12756c8bfa37ac656e9185a83c224ed8b452446988fc9d1832b",
 "outcome": "verified_partial",
 "pr": 290
}
```
