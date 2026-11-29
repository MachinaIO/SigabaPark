---
title: "Task summary: Recover the blinded terminal target from a QPT bit distinguisher with the same correlated header"
tags: [research-summary]
refs: [note:goal-e30dec5ceb4bf12756c8bfa37ac656e9185a83c224ed8b452446988fc9d1832b, theorem:AdvancedEncryption.WE.FourierTerminal.clean_amplitude, theorem:AdvancedEncryption.WE.FourierTerminal.costed_transfer, theorem:AdvancedEncryption.WE.FourierTerminal.residual_fiber, theorem:AdvancedEncryption.WE.FourierTerminal.syndrome_section, theorem:AdvancedEncryption.WE.FourierTerminal.weighted_recovery]
---

# Task summary: Recover the blinded terminal target from a QPT bit distinguisher with the same correlated header

Task `e537fd18-1068-4216-a3a3-5e50ee64d8d9` (design / expand), goal `e30dec5ceb4bf12756c8bfa37ac656e9185a83c224ed8b452446988fc9d1832b`, outcome `verified_partial`. Mathematical status comes from the records, not from this note.

Full affine gate packet and 24 syndromes can be simulated together from a fixed search challenge; output recovery is at least the retained good-block/sampler probability times the squared bit gap. All five Lean proofs passed the worker gate.

The locally accepted proof nodes are `AdvancedEncryption.WE.FourierTerminal.clean_amplitude`, `AdvancedEncryption.WE.FourierTerminal.costed_transfer`, `AdvancedEncryption.WE.FourierTerminal.residual_fiber`, `AdvancedEncryption.WE.FourierTerminal.syndrome_section`, `AdvancedEncryption.WE.FourierTerminal.weighted_recovery`.

The task records its interpretation and scope in `pq-we-fourier-terminal-joint-simulator.md`.

Remaining obligations

- Quantum hardware, full NAND provenance, compiled total resource overhead, and a sufficiently strong registered fixed assumption have not been proved.

```sigaba-summary-v1
{
 "schema": "sigaba.summary.v1",
 "task_id": "e537fd18-1068-4216-a3a3-5e50ee64d8d9",
 "goal": "e30dec5ceb4bf12756c8bfa37ac656e9185a83c224ed8b452446988fc9d1832b",
 "outcome": "verified_partial",
 "pr": 188
}
```
