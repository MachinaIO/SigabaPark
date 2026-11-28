---
title: "Task summary: Test a trapdoor-hinted Gaussian terminal with correlated source headers and a compressed evaluator"
tags: [research-summary]
refs: [definition:AffineCenterHeader, note:goal-e30dec5ceb4bf12756c8bfa37ac656e9185a83c224ed8b452446988fc9d1832b, theorem:AdvancedEncryption.WE.CenterHeader.cut, theorem:AdvancedEncryption.WE.CenterHeader.dense, theorem:AdvancedEncryption.WE.CenterHeader.fibers, theorem:AdvancedEncryption.WE.CenterHeader.terminal_ledger, theorem:AdvancedEncryption.WE.CenterHeader.walk]
---

# Task summary: Test a trapdoor-hinted Gaussian terminal with correlated source headers and a compressed evaluator

Task `988b029f-70a6-4d34-8d10-858e114ad3c2` (design / expand), goal `e30dec5ceb4bf12756c8bfa37ac656e9185a83c224ed8b452446988fc9d1832b`, outcome `verified_partial`. Mathematical status comes from the records, not from this note.

The official gate accepted all five solution nodes and the final 23-artifact snapshot. The explicit 128-input/4096-NAND undirected path family has exact joint NO simulation independent of the Gaussian center and near-center reconstruction from each accepting witness. Separate verified arithmetic covers dense-trapdoor cost and the 769-bit restricted-field terminal.

The locally accepted proof nodes are `AdvancedEncryption.WE.CenterHeader.cut`, `AdvancedEncryption.WE.CenterHeader.dense`, `AdvancedEncryption.WE.CenterHeader.fibers`, `AdvancedEncryption.WE.CenterHeader.terminal_ledger`, `AdvancedEncryption.WE.CenterHeader.walk`.

The task records its interpretation and scope in `pq-we-affine-gaussian-center-header.md`.

Remaining obligations

- No all-circuit, polynomial-cost inaccessible authorization supplier, quantum hardness proof or registered end-to-end clock. A compact representation of the same homogeneous trapdoor with supported evaluation remains open.

```sigaba-summary-v1
{
 "schema": "sigaba.summary.v1",
 "task_id": "988b029f-70a6-4d34-8d10-858e114ad3c2",
 "goal": "e30dec5ceb4bf12756c8bfa37ac656e9185a83c224ed8b452446988fc9d1832b",
 "outcome": "verified_partial",
 "pr": 185
}
```
