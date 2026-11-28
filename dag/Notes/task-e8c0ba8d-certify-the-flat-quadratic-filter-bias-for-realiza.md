---
title: "Task summary: Certify the flat quadratic filter bias for realizable path-shaped NAND parent graphs"
tags: [research-summary]
refs: [definition:PathFilter, note:goal-e30dec5ceb4bf12756c8bfa37ac656e9185a83c224ed8b452446988fc9d1832b, theorem:PathFilter.kernelWeight, theorem:PathFilter.totalRecurrence]
---

# Task summary: Certify the flat quadratic filter bias for realizable path-shaped NAND parent graphs

Task `e8c0ba8d-8ed3-4160-bf89-36a173c9bab0` (design / deepen), goal `e30dec5ceb4bf12756c8bfa37ac656e9185a83c224ed8b452446988fc9d1832b`, outcome `verified_partial`. Mathematical status comes from the records, not from this note.

For the universal flat quadratic filter in [task PR #263](https://github.com/MachinaIO/SigabaPark/pull/263), a legal 128-input, 4096-gate circuit realizes a 4096-edge path of parent pairs. Its optimal common parity bias has base-two logarithm approximately −1462.49413. The task note gives the wire indices, accepting inputs, and exact integer comparisons.

PathFilter.kernelWeight relates the number of binary solutions of the coordinate kernel equations to the squared pivot weight for every mask. PathFilter.totalRecurrence gives the exact sum of pivot weights over all masks, with initial values 1 and 3. Binary row reduction independently checks every mask through 12 vertices. The note identifies the rank moment via rank-nullity and derives the sample lower bounds using the flat-filter law from PR #263.

At success probability 3/4, a fixed accepting witness requires more than 2^2922 independent witnessed parity readouts. Even an arbitrary decoder of complete independent raw packets needs more than 2^1397 copies. Writing them explicitly exceeds the registered 2^100 encoder-time allowance. The output-length argument and statistical bounds are mathematical arguments in the note. The Lean nodes certify the kernel and sum identities. The example constrains this particular packet law on the original wire graph. Circuit-dependent filters, circuit simplification, and correlated encodings remain open routes to the larger witness-encryption goal. No quantum security reduction or complete scheme is claimed.

```sigaba-summary-v1
{
 "schema": "sigaba.summary.v1",
 "task_id": "e8c0ba8d-8ed3-4160-bf89-36a173c9bab0",
 "goal": "e30dec5ceb4bf12756c8bfa37ac656e9185a83c224ed8b452446988fc9d1832b",
 "outcome": "verified_partial",
 "pr": 269
}
```
