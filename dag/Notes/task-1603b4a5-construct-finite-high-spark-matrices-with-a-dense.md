---
title: "Task summary: Construct finite high-spark matrices with a dense bounded relation"
tags: [research-summary]
refs: [definition:HighSparkCyclicMatrix, note:goal-e30dec5ceb4bf12756c8bfa37ac656e9185a83c224ed8b452446988fc9d1832b]
---

# Task summary: Construct finite high-spark matrices with a dense bounded relation

Task `1603b4a5-54dd-4221-97d7-327fe8a4196a` (design / deepen), goal `e30dec5ceb4bf12756c8bfa37ac656e9185a83c224ed8b452446988fc9d1832b`, outcome `verified_solution`. Mathematical status comes from the records, not from this note.

The explicit matrix over the field of 769 elements has 128 rows and 64 columns. Each column sums to zero. Vandermonde independence shows that every nonzero modular dual vector has more than 64 nonzero coordinates. Every nonzero integer dual vector has ℓ₁ norm greater than 64. The definitions module contains proofs of these facts and passed the Sigaba checker. PR #309 applies the matrix to the finite distribution in #305.

```sigaba-summary-v1
{
 "schema": "sigaba.summary.v1",
 "task_id": "1603b4a5-54dd-4221-97d7-327fe8a4196a",
 "goal": "e30dec5ceb4bf12756c8bfa37ac656e9185a83c224ed8b452446988fc9d1832b",
 "outcome": "verified_solution",
 "pr": 308
}
```
