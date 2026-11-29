---
title: "Task summary: Evaluate packed low-digit ring GSW selectors against the complete cost cap"
tags: [research-summary]
refs: [definition:PackedRingPacket, note:goal-e30dec5ceb4bf12756c8bfa37ac656e9185a83c224ed8b452446988fc9d1832b, theorem:AdvancedEncryption.WE.PackedRing.bounds, theorem:AdvancedEncryption.WE.PackedRing.digitUniform, theorem:AdvancedEncryption.WE.PackedRing.frameBound, theorem:AdvancedEncryption.WE.PackedRing.idealShares, theorem:AdvancedEncryption.WE.PackedRing.lowLift, theorem:AdvancedEncryption.WE.PackedRing.noise, theorem:AdvancedEncryption.WE.PackedRing.productPhase, theorem:AdvancedEncryption.WE.PackedRing.radixNoise, theorem:AdvancedEncryption.WE.PackedRing.scalarPrice, theorem:AdvancedEncryption.WE.PackedRing.singleCoeff]
---

# Task summary: Evaluate packed low-digit ring GSW selectors against the complete cost cap

Task `0d4f4ba8-7fdd-4147-9b05-3e7b38fd515e` (design / deepen), goal `e30dec5ceb4bf12756c8bfa37ac656e9185a83c224ed8b452446988fc9d1832b`, outcome `verified_partial`. Mathematical status comes from the records, not from this note.

One fixed ordinary RingLWE challenge supplies an entire own-low-digit selector bank. A 53-row polynomial packet selects all 1024 bits of a fresh monomial phase. A separately simulatable linear-share terminal hides on rank-separated false instances. Explicit binary serialization rules out two layouts at the 2^32 engineering target.

The locally accepted proof nodes are `AdvancedEncryption.WE.PackedRing.bounds`, `AdvancedEncryption.WE.PackedRing.digitUniform`, `AdvancedEncryption.WE.PackedRing.frameBound`, `AdvancedEncryption.WE.PackedRing.idealShares`, `AdvancedEncryption.WE.PackedRing.lowLift`, `AdvancedEncryption.WE.PackedRing.noise`, `AdvancedEncryption.WE.PackedRing.productPhase`, `AdvancedEncryption.WE.PackedRing.radixNoise`, `AdvancedEncryption.WE.PackedRing.scalarPrice`, `AdvancedEncryption.WE.PackedRing.singleCoeff`.

The task records its interpretation and scope in `packed-lower-ring-replay.md`, `packed-lower-ring-selector.md`.

Remaining obligations

- The analytic argument and separately checked finite tables have not been integrated into a costed registered Machine reduction on the expanded RingLWE input encoding.
- The public rank-separated terminal does not cover general false NAND circuits. A witness-conditioned terminal, universal correctness, full issuer/decoder cost and post-quantum security remain open.

```sigaba-summary-v1
{
 "schema": "sigaba.summary.v1",
 "task_id": "0d4f4ba8-7fdd-4147-9b05-3e7b38fd515e",
 "goal": "e30dec5ceb4bf12756c8bfa37ac656e9185a83c224ed8b452446988fc9d1832b",
 "outcome": "verified_partial",
 "pr": 208
}
```
