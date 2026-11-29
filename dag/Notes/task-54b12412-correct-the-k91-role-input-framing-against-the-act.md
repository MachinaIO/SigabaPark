---
title: "Task summary: Correct the K91 role input framing against the actual encStmt and validate the canonical replacement"
tags: [research-summary]
refs: [definition:CanonBroadcastRoles, note:goal-e30dec5ceb4bf12756c8bfa37ac656e9185a83c224ed8b452446988fc9d1832b, theorem:AdvancedEncryption.WE.CanonicalBroadcast.costs, theorem:AdvancedEncryption.WE.CanonicalBroadcast.frameCircuit, theorem:AdvancedEncryption.WE.CanonicalBroadcast.oldDisjoint, theorem:AdvancedEncryption.WE.CanonicalBroadcast.swapping]
---

# Task summary: Correct the K91 role input framing against the actual encStmt and validate the canonical replacement

Task `54b12412-5fa6-4966-8540-94ed03353e7c` (design / deepen), goal `e30dec5ceb4bf12756c8bfa37ac656e9185a83c224ed8b452446988fc9d1832b`, outcome `verified_partial`. Mathematical status comes from the records, not from this note.

Corrects PR 192: its old matcher rejected canonical statements. The actual registered frame has run lengths 8a+3 and 4b+1. Replacements recognize the K91 orbit and mixed YES/NO K90 tag family; role costs including descriptions are 2,681,878,938 and 4,134,572,790.

The locally accepted proof nodes are `AdvancedEncryption.WE.CanonicalBroadcast.costs`, `AdvancedEncryption.WE.CanonicalBroadcast.frameCircuit`, `AdvancedEncryption.WE.CanonicalBroadcast.oldDisjoint`, `AdvancedEncryption.WE.CanonicalBroadcast.swapping`.

The task records its interpretation and scope in `canonical-broadcast-role-erratum.md`, `canonical-broadcast-role-replay.md`.

Remaining obligations

- A full Lean run law for each implementation on all recognized inputs remains open, as does a generally correct encoder for arbitrary positive registered circuits.
- The present costs cannot be applied to a universal fallback or to a reduction from a cryptographic assumption.

```sigaba-summary-v1
{
 "schema": "sigaba.summary.v1",
 "task_id": "54b12412-5fa6-4966-8540-94ed03353e7c",
 "goal": "e30dec5ceb4bf12756c8bfa37ac656e9185a83c224ed8b452446988fc9d1832b",
 "outcome": "verified_partial",
 "pr": 200
}
```
