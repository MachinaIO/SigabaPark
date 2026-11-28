---
title: "Task summary: Eliminate the intermediate joins using shared terminal masks and two independent source pads"
tags: [research-summary]
refs: [definition:TerminalRectangle, note:goal-e30dec5ceb4bf12756c8bfa37ac656e9185a83c224ed8b452446988fc9d1832b, theorem:AdvancedEncryption.WE.Rectangle.hardAt, theorem:AdvancedEncryption.WE.Rectangle.incoming, theorem:AdvancedEncryption.WE.Rectangle.losing, theorem:AdvancedEncryption.WE.Rectangle.terminal, theorem:AdvancedEncryption.WE.Rectangle.transfer]
---

# Task summary: Eliminate the intermediate joins using shared terminal masks and two independent source pads

Task `2d93e155-6a2a-4628-a102-40e1752974c8` (design / deepen), goal `e30dec5ceb4bf12756c8bfa37ac656e9185a83c224ed8b452446988fc9d1832b`, outcome `verified_partial`. Mathematical status comes from the records, not from this note.

Clean official gate accepted all five complete proofs, including the terminal rectangle identity and conditional typed HardAt transfer. The definition and note passed. The primary static packet is 17,310,081 bits; 8,446 switches require 157 bits at unit cost ratio. No registered full-machine cost is claimed for the rectangle.

The locally accepted proof nodes are `AdvancedEncryption.WE.Rectangle.hardAt`, `AdvancedEncryption.WE.Rectangle.incoming`, `AdvancedEncryption.WE.Rectangle.losing`, `AdvancedEncryption.WE.Rectangle.terminal`, `AdvancedEncryption.WE.Rectangle.transfer`.

The task records its interpretation and scope in `pq-we-shared-terminal-rectangles.md`.

Remaining obligations

- Compile and price the actual hybrid simulators and a tight registered transducer for the independent-pair rectangle.
- Justify the concrete block assumption and post-quantum security, and supply context-bound openings across witnesses of every allowed NAND circuit.

```sigaba-summary-v1
{
 "schema": "sigaba.summary.v1",
 "task_id": "2d93e155-6a2a-4628-a102-40e1752974c8",
 "goal": "e30dec5ceb4bf12756c8bfa37ac656e9185a83c224ed8b452446988fc9d1832b",
 "outcome": "verified_partial",
 "pr": 181
}
```
