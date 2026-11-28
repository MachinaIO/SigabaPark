---
title: "Task summary: Formalize Short-Witness Gap-MinRank over Z, bit-decomposition break, and binary rank-gap amplification for LWE WE"
tags: [research-summary]
refs: [definition:WE_ShortMinRank, note:goal-e30dec5ceb4bf12756c8bfa37ac656e9185a83c224ed8b452446988fc9d1832b, theorem:AdvancedEncryption.WE.ShortMinRank.bit_decomp_break, theorem:AdvancedEncryption.WE.ShortMinRank.crt_slot_break, theorem:AdvancedEncryption.WE.ShortMinRank.nand_binary_rank_one]
---

# Task summary: Formalize Short-Witness Gap-MinRank over Z, bit-decomposition break, and binary rank-gap amplification for LWE WE

Task `3ae0bbd4-4681-4c9e-894b-2b1b826ffe59` (design / expand), goal `e30dec5ceb4bf12756c8bfa37ac656e9185a83c224ed8b452446988fc9d1832b`, outcome `verified_partial`. Mathematical status comes from the records, not from this note.

This task investigated Short-Witness Gap-MinRank over `ℤ` for `WE_CircuitSAT_Capped` and formalized two naive-repair breaks (`2^k M_j` bit-decomposition and CRT-slot embedding) that arise when porting Hair–Sahai MinRank (`arXiv:2609.18275`) from noiseless GGM to noisy LWE.

### Established (Lean-verified on `main`)
- **`definition:WE_ShortMinRank`** (`dag/Definitions/Def_WE_ShortMinRank.lean`, `OK`): Formalizes `Params`, binary outer product `outerProd`, `ValidNandMatrix`, gadget-expanded `gadgetEncY`, and CRT-slot `crtEncY`.
- **`theorem:AdvancedEncryption.WE.ShortMinRank.nand_binary_rank_one`** (`ACCEPTED`): Proves that any satisfying assignment `x` of any registered `Circuit n s` induces a strictly binary (`{0,1}`) rank-1 matrix `W = outerProd w` satisfying every linear constraint of `ValidNandMatrix`.
- **`theorem:AdvancedEncryption.WE.ShortMinRank.bit_decomp_break`** (`ACCEPTED`): Proves `gadgetEncY 1 - 2 • gadgetEncY 0 = E_1 - 2 • E_0` on every instance (YES and NO alike), breaking naive bit-decomposition immediately.
- **`theorem:AdvancedEncryption.WE.ShortMinRank.crt_slot_break`** (`ACCEPTED`): Proves that reducing `crtEncY = Q • (M_r * Z) + E_Y` modulo `Q` annihilates the signal and exposes `E_Y mod Q` on every instance.
- **`note:pq-we-short-witness-minrank`** (`OK`): Exhibits concrete rank-2 binary pseudo-witnesses on UNSAT NAND circuits, shows Kronecker tensor powers `W^{⊗ t}` exceed `2^100` by `t = 3` (`2^{124.4}` bits), and identifies matrix rigidity as the missing ingredient for small-coefficient rank-gap amplification.

```sigaba-summary-v1
{
 "schema": "sigaba.summary.v1",
 "task_id": "3ae0bbd4-4681-4c9e-894b-2b1b826ffe59",
 "goal": "e30dec5ceb4bf12756c8bfa37ac656e9185a83c224ed8b452446988fc9d1832b",
 "outcome": "verified_partial",
 "pr": 285
}
```
