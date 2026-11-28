---
title: "Task summary: Define the single-block router conjecture as a concrete SigabaNeo.Assumption"
tags: [research-summary]
refs: [definition:RouterBlockAssumption, note:goal-e30dec5ceb4bf12756c8bfa37ac656e9185a83c224ed8b452446988fc9d1832b]
---

# Task summary: Define the single-block router conjecture as a concrete SigabaNeo.Assumption

Task `dd4d6ebd-25b8-435a-969d-112fc50994c6` (design / deepen), goal `e30dec5ceb4bf12756c8bfa37ac656e9185a83c224ed8b452446988fc9d1832b`, outcome `candidate`. Mathematical status comes from the records, not from this note.

RouterBlockCandidate.singleBlock128 defines a concrete SigabaNeo.Assumption at Unit. The real law runs the PR 173 machine on a freshly sampled uniform 256-bit key. The ideal law is a uniform 512-bit string. The observer receives one output and the experiment takes no circuit as input. The checked definition and metadata fix the experiment, the source revision and a proposed H(()) = 128.

PR 174 gives a two-sided hybrid loss of up to 67,576 before charging wrapper cost. The proposed strength alone therefore does not certify a 128-bit router. PR 179 reviews this precise declaration. Its hardness, registry admission, quantum security, same-key two-block security and adaptive-oracle security are distinct outstanding questions.

```sigaba-summary-v1
{
 "schema": "sigaba.summary.v1",
 "task_id": "dd4d6ebd-25b8-435a-969d-112fc50994c6",
 "goal": "e30dec5ceb4bf12756c8bfa37ac656e9185a83c224ed8b452446988fc9d1832b",
 "outcome": "candidate",
 "pr": 178
}
```
