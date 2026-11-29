---
title: "Task summary: Compile branch-specific multilinear representations without materializing a common-order truth matrix"
tags: [research-summary]
refs: [definition:MixedOrderCircuit, definition:MixedOrderMask, definition:MixedOrderMaskMachine, note:goal-e30dec5ceb4bf12756c8bfa37ac656e9185a83c224ed8b452446988fc9d1832b]
---

# Task summary: Compile branch-specific multilinear representations without materializing a common-order truth matrix

Task `b073c65d-68ea-4959-9019-0d028ec98bc8` (design / deepen), goal `e30dec5ceb4bf12756c8bfa37ac656e9185a83c224ed8b452446988fc9d1832b`, outcome `verified_partial`. Mathematical status comes from the records, not from this note.

The verified mixed-order compiler checks encoded NAND statements, yields a whole-circuit multilinear extension and exactly decides its resolved cofactors. The mask interpreter and its 2659-cost local machine are verified. Seven artifacts match the successful official snapshot.

The task records its interpretation and scope in `mixed-order-structure-check.md`.

Remaining obligations

- Implement the whole registered Enc/Dec machine and certify the full tuple parser, unary addressing, mask routing/storage, reset, output and descriptor costs. The local mask scanner and layout traversal counts cover only part of that cost.
- Provide an all-circuit fallback preserving YES correctness and false-statement hiding. Structural failure can occur on either class.

```sigaba-summary-v1
{
 "schema": "sigaba.summary.v1",
 "task_id": "b073c65d-68ea-4959-9019-0d028ec98bc8",
 "goal": "e30dec5ceb4bf12756c8bfa37ac656e9185a83c224ed8b452446988fc9d1832b",
 "outcome": "verified_partial",
 "pr": 190
}
```
