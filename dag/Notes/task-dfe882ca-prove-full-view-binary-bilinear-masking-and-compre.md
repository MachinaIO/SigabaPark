---
title: "Task summary: Prove full-view binary bilinear masking and compress repeated joint-table columns"
tags: [research-summary]
refs: [definition:BinaryBilinearCounts, note:goal-e30dec5ceb4bf12756c8bfa37ac656e9185a83c224ed8b452446988fc9d1832b, theorem:AdvancedEncryption.WE.BinaryBilinear.aggregate_law, theorem:AdvancedEncryption.WE.BinaryBilinear.character_cell, theorem:AdvancedEncryption.WE.BinaryBilinear.support_codimension, theorem:AdvancedEncryption.WE.BinaryBilinear.triple_discrepancy]
---

# Task summary: Prove full-view binary bilinear masking and compress repeated joint-table columns

Task `dfe882ca-e428-4e94-8b64-5cc06c66d19e` (design / deepen), goal `e30dec5ceb4bf12756c8bfa37ac656e9185a83c224ed8b452446988fc9d1832b`, outcome `verified_partial`. Mathematical status comes from the records, not from this note.

Official worker gate passed with four ACCEPTED solutions and seven OK entries across 20 files. Derived full-packet distance, repeated-column sampler, a bounded-width census, and a high-rank obstruction.

The locally accepted proof nodes are `AdvancedEncryption.WE.BinaryBilinear.aggregate_law`, `AdvancedEncryption.WE.BinaryBilinear.character_cell`, `AdvancedEncryption.WE.BinaryBilinear.support_codimension`, `AdvancedEncryption.WE.BinaryBilinear.triple_discrepancy`.

The task records its interpretation and scope in `pq-we-binary-bilinear-full-view.md`, `pq-we-binary-bilinear-large-rank.md`.

Remaining obligations

- No coverage proof for arbitrary false NAND circuits; joint-row projections with units in every group reveal the total bit.
- Neither the entire Fourier proof nor the frontier runtime is formalized in Lean. Four constituent exact lemmas were accepted.
- No concrete registered end-to-end Machine, serialized descriptor, or post-quantum WE assumption reduction.

```sigaba-summary-v1
{
 "schema": "sigaba.summary.v1",
 "task_id": "dfe882ca-e428-4e94-8b64-5cc06c66d19e",
 "goal": "e30dec5ceb4bf12756c8bfa37ac656e9185a83c224ed8b452446988fc9d1832b",
 "outcome": "verified_partial",
 "pr": 197
}
```
