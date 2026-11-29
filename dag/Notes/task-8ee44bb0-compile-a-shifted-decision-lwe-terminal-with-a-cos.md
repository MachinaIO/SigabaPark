---
title: "Task summary: Compile a shifted decision-LWE terminal with a costed full-rank issuer and joint NO simulation"
tags: [research-summary]
refs: [definition:ShiftedDecisionTerminal, note:goal-e30dec5ceb4bf12756c8bfa37ac656e9185a83c224ed8b452446988fc9d1832b]
---

# Task summary: Compile a shifted decision-LWE terminal with a costed full-rank issuer and joint NO simulation

Task `8ee44bb0-2c3e-426b-be1d-ce0dd4296f99` (design / deepen), goal `e30dec5ceb4bf12756c8bfa37ac656e9185a83c224ed8b452446988fc9d1832b`, outcome `verified_partial`. Mathematical status comes from the records, not from this note.

The official worker gate passed the retained-secret dimension-512 shifted decision-LWE terminal and its note. Its complete matrix issuer and native-packet decoder have combined cost 15807641186463645696 < 2^64. Native prefix and mixed shift converters, the fixed decision permutation, and the quantitative conditional reduction are included.

The task records its interpretation and scope in `shifted-decision-terminal.md`.

Remaining obligations

- Full all-input Machine.run PMF and calibrated cost of a complete adversary/simulator wrapper remain open.
- A general NAND-to-private-authorization supplier, its full false auxiliary view, and a calibrated quantum hardness premise remain open.

```sigaba-summary-v1
{
 "schema": "sigaba.summary.v1",
 "task_id": "8ee44bb0-2c3e-426b-be1d-ce0dd4296f99",
 "goal": "e30dec5ceb4bf12756c8bfa37ac656e9185a83c224ed8b452446988fc9d1832b",
 "outcome": "verified_partial",
 "pr": 194
}
```
