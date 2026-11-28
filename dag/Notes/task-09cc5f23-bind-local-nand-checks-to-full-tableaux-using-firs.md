---
title: "Task summary: Bind local NAND checks to full tableaux using first-failure shifts and audit the public-key-pair hybrid"
tags: [research-summary]
refs: [definition:TableauShiftAudit, note:goal-e30dec5ceb4bf12756c8bfa37ac656e9185a83c224ed8b452446988fc9d1832b, theorem:AdvancedEncryption.WE.TableauAudit.full_oracle, theorem:AdvancedEncryption.WE.TableauAudit.independent_masters, theorem:AdvancedEncryption.WE.TableauAudit.miss_error, theorem:AdvancedEncryption.WE.TableauAudit.pair_laws]
---

# Task summary: Bind local NAND checks to full tableaux using first-failure shifts and audit the public-key-pair hybrid

Task `09cc5f23-4af5-4f42-8021-0d53b84a652e` (design / expand), goal `e30dec5ceb4bf12756c8bfa37ac656e9185a83c224ed8b452446988fc9d1832b`, outcome `verified_partial`. Mathematical status comes from the records, not from this note.

All four proof solutions ACCEPTED and six nodes OK. The note includes the full-size affine pooling obstruction, checked §4.4 source comparison, joint-key separation and an independent-master cycle candidate.

The locally accepted proof nodes are `AdvancedEncryption.WE.TableauAudit.full_oracle`, `AdvancedEncryption.WE.TableauAudit.independent_masters`, `AdvancedEncryption.WE.TableauAudit.miss_error`, `AdvancedEncryption.WE.TableauAudit.pair_laws`.

The task records its interpretation and scope in `pq-we-first-failure-tableau.md`.

Remaining obligations

- Simulate both public headers of the cross-master cycle, including every auxiliary field; or give a different public issuer.
- Price complete honest machines, quantitative reduction and quantum hardness under a circuit-independent registered premise.

```sigaba-summary-v1
{
 "schema": "sigaba.summary.v1",
 "task_id": "09cc5f23-4af5-4f42-8021-0d53b84a652e",
 "goal": "e30dec5ceb4bf12756c8bfa37ac656e9185a83c224ed8b452446988fc9d1832b",
 "outcome": "verified_partial",
 "pr": 184
}
```
