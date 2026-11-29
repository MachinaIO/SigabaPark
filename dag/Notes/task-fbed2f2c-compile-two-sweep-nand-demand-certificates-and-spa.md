---
title: "Task summary: Compile two-sweep NAND demand certificates and sparse residual choices into registered roles"
tags: [research-summary]
refs: [definition:NandDemandRoles, note:goal-e30dec5ceb4bf12756c8bfa37ac656e9185a83c224ed8b452446988fc9d1832b, theorem:AdvancedEncryption.WE.Demand.costs, theorem:AdvancedEncryption.WE.Demand.forward, theorem:AdvancedEncryption.WE.Demand.guidedSparse, theorem:AdvancedEncryption.WE.Demand.original]
---

# Task summary: Compile two-sweep NAND demand certificates and sparse residual choices into registered roles

Task `fbed2f2c-e0df-4710-be80-914dc4e8e364` (design / deepen), goal `e30dec5ceb4bf12756c8bfa37ac656e9185a83c224ed8b452446988fc9d1832b`, outcome `verified_partial`. Mathematical status comes from the records, not from this note.

A four-tape issuer reads full NAND statements, issuing the message when its search supplies an accepting assignment. Both registered roles cost 1,287,271,378. Four direct proofs cover the semantic bounds, guided choices and costs. Actual transitions recover all 128 planted bits on four instances and reject a positive circuit requiring 128 right choices under the sparse policy.

The locally accepted proof nodes are `AdvancedEncryption.WE.Demand.costs`, `AdvancedEncryption.WE.Demand.forward`, `AdvancedEncryption.WE.Demand.guidedSparse`, `AdvancedEncryption.WE.Demand.original`.

The task records its interpretation and scope in `nand-demand-native-replay.md`, `nand-demand-native.md`.

Remaining obligations

- An all-input theorem connecting both finite controls to the semantic folds and framed output remains open.
- Inconclusive positive circuits still need a witness-conditioned private continuation, its costs, and its security reduction to a fixed assumption.

```sigaba-summary-v1
{
 "schema": "sigaba.summary.v1",
 "task_id": "fbed2f2c-e0df-4710-be80-914dc4e8e364",
 "goal": "e30dec5ceb4bf12756c8bfa37ac656e9185a83c224ed8b452446988fc9d1832b",
 "outcome": "verified_partial",
 "pr": 204
}
```
