---
title: "Task summary: Build a public one-bit release for fixed-LWE signed residual checks"
tags: [research-summary]
refs: [definition:ResidualCube, note:goal-e30dec5ceb4bf12756c8bfa37ac656e9185a83c224ed8b452446988fc9d1832b, theorem:AdvancedEncryption.WE.ResidualRelease.bad_header_hybrid, theorem:AdvancedEncryption.WE.ResidualRelease.cube_completion, theorem:AdvancedEncryption.WE.ResidualRelease.fault_reconstruction, theorem:AdvancedEncryption.WE.ResidualRelease.ramified_unit, theorem:AdvancedEncryption.WE.ResidualRelease.valuation_geometric]
---

# Task summary: Build a public one-bit release for fixed-LWE signed residual checks

Task `a67ab5c5-d44d-4a22-bd9a-08f08ffffb5e` (design / expand), goal `e30dec5ceb4bf12756c8bfa37ac656e9185a83c224ed8b452446988fc9d1832b`, outcome `verified_partial`. Mathematical status comes from the records, not from this note.

The official gate passed all 24 files: five Lean solutions ACCEPTED; one definition, five statements and both notes OK. The scoped result covers statistical preservation of false inputs and a concrete failure of low-degree public release. A general WE ciphertext remains open.

The locally accepted proof nodes are `AdvancedEncryption.WE.ResidualRelease.bad_header_hybrid`, `AdvancedEncryption.WE.ResidualRelease.cube_completion`, `AdvancedEncryption.WE.ResidualRelease.fault_reconstruction`, `AdvancedEncryption.WE.ResidualRelease.ramified_unit`, `AdvancedEncryption.WE.ResidualRelease.valuation_geometric`.

The task records its interpretation and scope in `pq-we-residual-hash-false-language.md`, `pq-we-synthetic-zero-release.md`.

Remaining obligations

- The conditional composition requires an independently secure inner public WE for a differently sized compressed relation.
- No general full-ciphertext simulator or complete registered Machine cost for all NAND circuits.

```sigaba-summary-v1
{
 "schema": "sigaba.summary.v1",
 "task_id": "a67ab5c5-d44d-4a22-bd9a-08f08ffffb5e",
 "goal": "e30dec5ceb4bf12756c8bfa37ac656e9185a83c224ed8b452446988fc9d1832b",
 "outcome": "verified_partial",
 "pr": 215
}
```
