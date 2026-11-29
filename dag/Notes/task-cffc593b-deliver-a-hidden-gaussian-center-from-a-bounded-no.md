---
title: "Task summary: Deliver a hidden Gaussian center from a bounded-norm NAND preimage without exposing its error frame"
tags: [research-summary]
refs: [definition:ShortNand, note:goal-e30dec5ceb4bf12756c8bfa37ac656e9185a83c224ed8b452446988fc9d1832b, theorem:AdvancedEncryption.WE.ShortFrame.complementary, theorem:AdvancedEncryption.WE.ShortFrame.gap, theorem:AdvancedEncryption.WE.ShortFrame.portRep, theorem:AdvancedEncryption.WE.ShortFrame.rankMask]
---

# Task summary: Deliver a hidden Gaussian center from a bounded-norm NAND preimage without exposing its error frame

Task `cffc593b-3c17-4266-a13c-051c27a2e357` (design / expand), goal `e30dec5ceb4bf12756c8bfa37ac656e9185a83c224ed8b452446988fc9d1832b`, outcome `verified_partial`. Mathematical status comes from the records, not from this note.

The four-row integer fiber detects precisely accepting NAND traces at squared norm G with next possible norm at least G+2. A two-evaluation rounding on a full-size NO recovers a point in the honest ball for any hidden integral isometry at large modulus. Rank-certified unary circuits admit full NO header simulation.

The locally accepted proof nodes are `AdvancedEncryption.WE.ShortFrame.complementary`, `AdvancedEncryption.WE.ShortFrame.gap`, `AdvancedEncryption.WE.ShortFrame.portRep`, `AdvancedEncryption.WE.ShortFrame.rankMask`.

The task records its interpretation and scope in `pq-we-short-nand-hidden-frame.md`.

Remaining obligations

- General NAND NO inputs admit signed pseudotraces. A complete construction must avoid arbitrary affine combinations of publicly evaluable signed solutions while permitting each honest witness to recover the bit.
- No reduction to the exact registered fixed game against quantum algorithms or complete registered bit-machine cost theorem is established.

```sigaba-summary-v1
{
 "schema": "sigaba.summary.v1",
 "task_id": "cffc593b-3c17-4266-a13c-051c27a2e357",
 "goal": "e30dec5ceb4bf12756c8bfa37ac656e9185a83c224ed8b452446988fc9d1832b",
 "outcome": "verified_partial",
 "pr": 189
}
```
