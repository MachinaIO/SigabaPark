---
title: "Task summary: Compute local reachability from unary-encoded NAND gates within the native encoder budget"
tags: [research-summary]
refs: [definition:VariableLocalReplay, definition:VariableTagFront, note:goal-e30dec5ceb4bf12756c8bfa37ac656e9185a83c224ed8b452446988fc9d1832b, theorem:AdvancedEncryption.WE.VariableTag.GateAddress, theorem:AdvancedEncryption.WE.VariableTag.NativeCosts, theorem:AdvancedEncryption.WE.VariableTag.ReplayBudget, theorem:AdvancedEncryption.WE.VariableTag.ScalarProgram, theorem:AdvancedEncryption.WE.VariableTag.TagWitness]
---

# Task summary: Compute local reachability from unary-encoded NAND gates within the native encoder budget

Task `0dd4c366-45e1-4770-bb13-0bbedf80f707` (design / deepen), goal `e30dec5ceb4bf12756c8bfa37ac656e9185a83c224ed8b452446988fc9d1832b`, outcome `verified_partial`. Mathematical status comes from the records, not from this note.

Complete scalar wire-array agreement and rejection equivalence for any byte-addressed local NAND program. The native variable-block encoder/decoder costs 2874079728. Also checked a post-snapshot exact physical replay law for prepared descriptors.

Accepted proof files in this task address `AdvancedEncryption.WE.VariableTag.GateAddress`, `AdvancedEncryption.WE.VariableTag.NativeCosts`, `AdvancedEncryption.WE.VariableTag.ReplayBudget`, `AdvancedEncryption.WE.VariableTag.ScalarProgram`, `AdvancedEncryption.WE.VariableTag.TagWitness`.

Open questions

- Full registered run law from encArgs through all parser, assignment/role boundaries, directory and issuer; unrestricted shared-wire compiler and machine-level security reduction.

All 26 listed files match the official verification snapshot. Additional experiments mentioned in the handoff fall outside that snapshot.

```sigaba-summary-v1
{
 "schema": "sigaba.summary.v1",
 "task_id": "0dd4c366-45e1-4770-bb13-0bbedf80f707",
 "goal": "e30dec5ceb4bf12756c8bfa37ac656e9185a83c224ed8b452446988fc9d1832b",
 "outcome": "verified_partial",
 "pr": 257
}
```
