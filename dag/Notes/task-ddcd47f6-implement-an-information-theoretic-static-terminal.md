---
title: "Task summary: Implement an information-theoretic static terminal using a 63-term separating code"
tags: [research-summary]
refs: [definition:SeparatingCoherent, definition:SeparatingPrivateSampler, definition:SeparatingStaticRelease, definition:SeparatingTerminalDirect, definition:SeparatingTerminalMachine, definition:WE_SeparatingTerminal, note:goal-e30dec5ceb4bf12756c8bfa37ac656e9185a83c224ed8b452446988fc9d1832b]
---

# Task summary: Implement an information-theoretic static terminal using a 63-term separating code

Task `ddcd47f6-70cd-4b4a-9ebd-3372676df7a6` (design / expand), goal `e30dec5ceb4bf12756c8bfa37ac656e9185a83c224ed8b452446988fc9d1832b`, outcome `verified_partial`. Mathematical status comes from the records, not from this note.

The official worker gate passed the complete 17-artifact snapshot, including the new static packet issuer and scanner. Their joint dense description and clock cost is 1726928844. Two registered-size controlled-coin replays compared all 4815361 framed public bits and all 798336 retained pads to the reference law, recovering the prescribed output.

The task records its interpretation and scope in `we-separating-coherent-sampler.md`, `we-separating-static-release.md`, `we-separating-terminal-direct.md`, `we-separating-terminal-machine.md`, `we-separating-terminal.md`.

Remaining obligations

- The static flag relation is local. Machine.run does not return its private work tape. A witness-conditioned supplier, coherent-access reduction and full all-circuit scheme remain open.
- A fully composed Lean Machine.run correctness/PMF proof remains open; the machine and individual emission/cost identities are typed.

```sigaba-summary-v1
{
 "schema": "sigaba.summary.v1",
 "task_id": "ddcd47f6-70cd-4b4a-9ebd-3372676df7a6",
 "goal": "e30dec5ceb4bf12756c8bfa37ac656e9185a83c224ed8b452446988fc9d1832b",
 "outcome": "verified_partial",
 "pr": 182
}
```
