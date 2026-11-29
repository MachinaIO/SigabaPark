---
title: "Task summary: Verify full secret-polynomial ring GSW encryption via square-zero lifting"
tags: [research-summary]
refs: [definition:SquareZeroSelfKey, note:goal-e30dec5ceb4bf12756c8bfa37ac656e9185a83c224ed8b452446988fc9d1832b, theorem:SquareZeroSelfKey.bankLaw]
---

# Task summary: Verify full secret-polynomial ring GSW encryption via square-zero lifting

Task `95a63f34-f826-496e-aa10-669e7bf64fb5` (design / deepen), goal `e30dec5ceb4bf12756c8bfa37ac656e9185a83c224ed8b452446988fc9d1832b`, outcome `verified_partial`. Mathematical status comes from the records, not from this note.

SquareZeroSelfKey.bankLaw establishes the simultaneous conditional real-bank fiber identity and the ideal-bank permutation for square-zero lifting. The theorem includes the coefficient error interval [-786432,786431] and the decoder half-count. The official verifier accepted its complete proof and checked the statement, definition and original research note.

The proposed fixed-source reduction uses twenty Ring-LWE samples. The theorem takes the conditioned algebraic inputs as specified. The entire native sample-generation and packing program, its registered cost, the separate honest-right-row error estimate, and witness-conditioned release remain open. The phase identity alone cannot justify a complete external-product decoder.

```sigaba-summary-v1
{
 "schema": "sigaba.summary.v1",
 "task_id": "95a63f34-f826-496e-aa10-669e7bf64fb5",
 "goal": "e30dec5ceb4bf12756c8bfa37ac656e9185a83c224ed8b452446988fc9d1832b",
 "outcome": "verified_partial",
 "pr": 209
}
```
