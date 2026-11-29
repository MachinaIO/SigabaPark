---
title: "Task summary: Test fixed-shape short-sum witness release with centered coefficients and correlated phase noise"
tags: [research-summary]
refs: [definition:ChoiceFourier, definition:ShortDefect, definition:ShortSumDigits, definition:ShortSumTrace, definition:SignedNANDFixture, note:goal-e30dec5ceb4bf12756c8bfa37ac656e9185a83c224ed8b452446988fc9d1832b]
---

# Task summary: Test fixed-shape short-sum witness release with centered coefficients and correlated phase noise

Task `c72d0859-bba1-4f42-9e38-a2021b29690a` (design / deepen), goal `e30dec5ceb4bf12756c8bfa37ac656e9185a83c224ed8b452446988fc9d1832b`, outcome `verified_partial`. Mathematical status comes from the records, not from this note.

Official gate passed all five Lean modules and the research note; all eleven listed files match the verifier snapshot byte for byte. The quadratic defect gives exact recovery and whole-table simulation on bounded authorized queries. Fixed-assumption succinct issuance remains open.

The task records its interpretation and scope in `short-sum-defect-release.md`.

Remaining obligations

- No succinct public issuer with a complete fixed-assumption simulation or registered cost proof. An explicit allowed-query table already has at least 2^128 entries on the full-size NO at T=1.
- The link from the materialized row generator to the Lean digit and trace arithmetic is by explicit derivation and executable replay.

```sigaba-summary-v1
{
 "schema": "sigaba.summary.v1",
 "task_id": "c72d0859-bba1-4f42-9e38-a2021b29690a",
 "goal": "e30dec5ceb4bf12756c8bfa37ac656e9185a83c224ed8b452446988fc9d1832b",
 "outcome": "verified_partial",
 "pr": 214
}
```
