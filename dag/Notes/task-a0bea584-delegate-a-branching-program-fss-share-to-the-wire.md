---
title: "Task summary: Delegate a branching-program FSS share to the wire-copy diagonal using encoded-output homomorphism"
tags: [research-summary]
refs: [definition:BPCopyTrace, note:goal-e30dec5ceb4bf12756c8bfa37ac656e9185a83c224ed8b452446988fc9d1832b, theorem:AdvancedEncryption.WE.BPCopyTrace.registeredDiagonal, theorem:AdvancedEncryption.WE.BPCopyTrace.roundedNonclosure]
---

# Task summary: Delegate a branching-program FSS share to the wire-copy diagonal using encoded-output homomorphism

Task `a0bea584-64a5-49fb-8579-4fbccba2ec9e` (design / expand), goal `e30dec5ceb4bf12756c8bfa37ac656e9185a83c224ed8b452446988fc9d1832b`, outcome `verified_partial`. Mathematical status comes from the records, not from this note.

For the occurrence branching program of a registered NAND circuit, restricting all copies of a wire to their shared bit recovers trace validity. BPCopyTrace.registeredDiagonal proves the characterization on that restricted domain. BPCopyTrace.roundedNonclosure supplies a finite counterexample to inferring a composable rounded label from the prescribed inter-party difference. The note gives a joint simulator for a finite list of published terminal evaluations on a NO instance and charges one evaluation per listed entry. Exhaustive Boolean controls distinguish consistent addresses from mixed copies.

The complete diagonal table has 2^4224 entries at the registered bound. Even listing one honest extension per primary assignment can require 2^128 entries. A succinct reusable restriction with a joint simulator, its concrete noise and security bounds, and an implementation inside the registered cost cap remain open.

```sigaba-summary-v1
{
 "schema": "sigaba.summary.v1",
 "task_id": "a0bea584-64a5-49fb-8579-4fbccba2ec9e",
 "goal": "e30dec5ceb4bf12756c8bfa37ac656e9185a83c224ed8b452446988fc9d1832b",
 "outcome": "verified_partial",
 "pr": 266
}
```
