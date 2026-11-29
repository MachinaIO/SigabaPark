---
title: "Task summary: Bind repeated trace-bit choices in a balanced permutation product for the full NAND verifier"
tags: [research-summary]
refs: [note:goal-e30dec5ceb4bf12756c8bfa37ac656e9185a83c224ed8b452446988fc9d1832b, theorem:AdvancedEncryption.WE.PermTrace.BlindedPath, theorem:AdvancedEncryption.WE.PermTrace.ChainAnd, theorem:AdvancedEncryption.WE.PermTrace.CrtCleanCost, theorem:AdvancedEncryption.WE.PermTrace.LocalNandSix, theorem:AdvancedEncryption.WE.PermTrace.SharedOrigin, theorem:AdvancedEncryption.WE.PermTrace.WidthTwentyCost]
---

# Task summary: Bind repeated trace-bit choices in a balanced permutation product for the full NAND verifier

Task `2d4e386b-5cfd-4a3a-81cb-1a20622dc94a` (design / expand), goal `e30dec5ceb4bf12756c8bfa37ac656e9185a83c224ed8b452446988fc9d1832b`, outcome `verified_partial`. Mathematical status comes from the records, not from this note.

The task constructs a 294,916-factor clean terminal on S51 for 4096 NAND gates and records bounds for its encoding and a shared-origin construction. The public first-read alternatives and the exact repeated-choice frontier give a scoped improvement and a remaining exponential obstruction. The final 26-file worker check accepted all six proofs, including SharedOrigin and CrtCleanCost, and both research notes passed.

A compact public issuer preserving the joint NO distribution across repeated choices, under a fixed assumption, remains open for arbitrary circuits. The complete honest-machine clocks and descriptions also require a separate implementation and proof.

```sigaba-summary-v1
{
 "schema": "sigaba.summary.v1",
 "task_id": "2d4e386b-5cfd-4a3a-81cb-1a20622dc94a",
 "goal": "e30dec5ceb4bf12756c8bfa37ac656e9185a83c224ed8b452446988fc9d1832b",
 "outcome": "verified_partial",
 "pr": 217
}
```
