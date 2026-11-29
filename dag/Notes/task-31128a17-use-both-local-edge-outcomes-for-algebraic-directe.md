---
title: "Task summary: Use both local edge outcomes for algebraic directed-path release and test witness-local decoding"
tags: [research-summary]
refs: [definition:PathRelease, definition:TwoLayerPath, note:goal-e30dec5ceb4bf12756c8bfa37ac656e9185a83c224ed8b452446988fc9d1832b, theorem:PathRelease.edgeInvariant, theorem:PathRelease.eraseCoordinate, theorem:PathRelease.localRead, theorem:PathRelease.nativeCounts, theorem:PathRelease.shift, theorem:TwoLayerPath.coreCost]
---

# Task summary: Use both local edge outcomes for algebraic directed-path release and test witness-local decoding

Task `31128a17-3cf4-466a-a3b1-a633f309178e` (design / expand), goal `e30dec5ceb4bf12756c8bfa37ac656e9185a83c224ed8b452446988fc9d1832b`, outcome `verified_partial`. Mathematical status comes from the records, not from this note.

Established the full edge/vertex transcript invariant and a two-internal-layer polynomial mask protocol with witness-local opening even when the true path count is zero in the field. The 4096-NAND positive/negative fixture costs seven output bits, five coins and native core cost 270869. Official verification accepted 31 files and all six Lean proof solutions.

Accepted proof files in this task address `PathRelease.edgeInvariant`, `PathRelease.eraseCoordinate`, `PathRelease.localRead`, `PathRelease.nativeCounts`, `PathRelease.shift`, `TwoLayerPath.coreCost`.

Open questions

- Bound the feature dimensions and validate a circuit representation for arbitrary registered NAND circuits. Actual statement parsing/framing and the global full-machine cost are outside these two cores.

```sigaba-summary-v1
{
 "schema": "sigaba.summary.v1",
 "task_id": "31128a17-3cf4-466a-a3b1-a633f309178e",
 "goal": "e30dec5ceb4bf12756c8bfa37ac656e9185a83c224ed8b452446988fc9d1832b",
 "outcome": "verified_partial",
 "pr": 260
}
```
