---
title: "Task summary: Compress NAND separator relations beyond the all-live K91 incidence minor"
tags: [research-summary]
refs: [definition:SemSep, definition:SemSepRole, note:goal-e30dec5ceb4bf12756c8bfa37ac656e9185a83c224ed8b452446988fc9d1832b, theorem:AdvancedEncryption.WE.Broadcast.cut, theorem:AdvancedEncryption.WE.Broadcast.general, theorem:AdvancedEncryption.WE.Broadcast.pinSplit, theorem:AdvancedEncryption.WE.Broadcast.roleCost, theorem:AdvancedEncryption.WE.Broadcast.stable]
---

# Task summary: Compress NAND separator relations beyond the all-live K91 incidence minor

Task `c736e6fd-9c53-4ab2-8941-06e1d3db44a4` (design / expand), goal `e30dec5ceb4bf12756c8bfa37ac656e9185a83c224ed8b452446988fc9d1832b`, outcome `verified_partial`. Mathematical status comes from the records, not from this note.

The constrained broadcast relation compresses the all-live 4096-gate K91-minor fixture. The first-reset accounting and pin-splitting identities describe its exact semantics under boundary pins. The proofs also account for a pair of finite-control descriptions and their clocks.

The original native matcher uses an incorrect input-frame convention: its size bound of 1,286,883,714 does not certify recognition of the canonical encStmt workload. The follow-up [PR 200](https://github.com/MachinaIO/SigabaPark/pull/200) identifies the canonical run lengths and records replacement matchers. The framing error is independent of the semantic separator identities. Coverage and cost over arbitrary registered NAND circuits remain open.

```sigaba-summary-v1
{
 "schema": "sigaba.summary.v1",
 "task_id": "c736e6fd-9c53-4ab2-8941-06e1d3db44a4",
 "goal": "e30dec5ceb4bf12756c8bfa37ac656e9185a83c224ed8b452446988fc9d1832b",
 "outcome": "verified_partial",
 "pr": 192
}
```
