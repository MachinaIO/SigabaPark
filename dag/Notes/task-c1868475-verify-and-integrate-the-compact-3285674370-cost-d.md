---
title: "Task summary: Verify and integrate the compact 3285674370-cost decision-LWE terminal pair"
tags: [research-summary]
refs: [definition:CompactNandRelease, definition:CompactRowMachines, note:goal-e30dec5ceb4bf12756c8bfa37ac656e9185a83c224ed8b452446988fc9d1832b]
---

# Task summary: Verify and integrate the compact 3285674370-cost decision-LWE terminal pair

Task `c1868475-8a74-4682-a0ab-44df6f0ef1ad` (design / deepen), goal `e30dec5ceb4bf12756c8bfa37ac656e9185a83c224ed8b452446988fc9d1832b`, outcome `verified_partial`. Mathematical status comes from the records, not from this note.

The official gate accepted both definition nodes and the research note. The actual registered role pair, including its three-probe NAND frontend, framing, issuance, secret release and decryption, has WE.cost=3082388174. All NO circuits have a fixed all-zero release prefix. Correctness applies when any of the three probes satisfies the statement; general YES witness recovery remains open.

The task records its interpretation and scope in `compact-nand-release.md`.

Remaining obligations

- A general NAND witness-conditioned source, the full Machine.run PMF and calibrated quantum security are open.

```sigaba-summary-v1
{
 "schema": "sigaba.summary.v1",
 "task_id": "c1868475-8a74-4682-a0ab-44df6f0ef1ad",
 "goal": "e30dec5ceb4bf12756c8bfa37ac656e9185a83c224ed8b452446988fc9d1832b",
 "outcome": "verified_partial",
 "pr": 201
}
```
