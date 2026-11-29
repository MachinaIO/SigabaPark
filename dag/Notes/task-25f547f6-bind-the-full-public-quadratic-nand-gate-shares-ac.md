---
title: "Task summary: Bind the full public quadratic NAND gate shares across affine tableau projections"
tags: [research-summary]
refs: [definition:ParabolaChain, definition:ParabolaEmitter, definition:ParabolaLine, definition:ProjectedParabola, note:goal-e30dec5ceb4bf12756c8bfa37ac656e9185a83c224ed8b452446988fc9d1832b]
---

# Task summary: Bind the full public quadratic NAND gate shares across affine tableau projections

Task `25f547f6-a231-4afd-a6d8-7edfa77dd158` (design / expand), goal `e30dec5ceb4bf12756c8bfa37ac656e9185a83c224ed8b452446988fc9d1832b`, outcome `verified_partial`. Mathematical status comes from the records, not from this note.

The official worker gate accepted all ten artifacts. The full-view criterion, exact XOR composition, long-chain obstruction, non-singleton square-overlap calculation, and static emitter with its exact Machine cost are established. The bounded expand task is complete; general witness encryption remains open.

The task records its interpretation and scope in `projected-parabola-chain.md`, `projected-parabola-emitter.md`.

Remaining obligations

- The chain obstruction defeats independent groups admitting separate unit readouts on the original affine relation. General NO security needs additional cross-group consistency or a different mechanism.
- A registered all-circuit compiler with verified dynamic projection, randomness, decoder and a complete fixed-registry security proof is open.

```sigaba-summary-v1
{
 "schema": "sigaba.summary.v1",
 "task_id": "25f547f6-a231-4afd-a6d8-7edfa77dd158",
 "goal": "e30dec5ceb4bf12756c8bfa37ac656e9185a83c224ed8b452446988fc9d1832b",
 "outcome": "verified_partial",
 "pr": 195
}
```
