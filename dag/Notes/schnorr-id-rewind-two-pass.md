---
title: Schnorr identification - rewind_machineC reduced to a log-and-replay machine (twoPass_machineC)
refs: [theorem:Foundations.SchnorrID.rewind_machineC, theorem:Foundations.SchnorrID.twoPass_machineC, definition:Foundations_RewindKit, definition:Foundations_SchnorrID_TwoPass, solution:Foundations_SchnorrID_rewind_machineC/Sub_twoPass, note:schnorr-id-machine-parts]
tags: [strategy]
---
## What is proved

* `Def_Foundations_RewindKit` (generic, any program `Split.Prog Q R α`, any challenger):
  pass 1 `runLog` (log coins until the first stopping query, run to the end; `runLog_eq`),
  pass 2 `runFrom` (logged coins first, then fresh; `runFrom_nil`), and the **replay lemma**
  `runFrom_eq_resume`: if non-stopping queries are answered by point masses (in the states of a
  preserved invariant), re-running from the start on the logged coins is `resume` of the split
  outcome. Hence `twoPass_eq` / `twoPass_eq_answer`: log-then-replay is the rewinding experiment
  (two independent continuations, independent uniform challenges). Also `recO` (record the answer
  to the first stopping query) and `coinQ` / `runWith_coinQ` (coins as queries, exact).
* `Def_Foundations_SchnorrID_TwoPass`: `orec_det` (the challenger is a point mass before the
  attempt under `Inv0`), **`forkOutC_eq_twoPassOutC`** (equality of laws under `LawsC`), and
  `rewindReductionC_of_twoPass` (same `K`, `e`).
* Sketch `Sub_twoPass` of `rewind_machineC` from the open node `twoPass_machineC`.

## Open: `twoPass_machineC` (plan)

`B` never copies a continuation: it simulates `A` twice. Keep the coin log **on a work tape of
`B`** (one cell per simulated step), not in a handler state read by bounded-clock routines: with
`fwdMachine`, every coin query would cost the routine clock `Q >= time A` (scan to the next log
entry), so the cost would be `cost(A)^2`, not linear.

1. Simulate `A` (its tapes + log tape + a store tape), writing each step's coin on the log until
   the attempt, recognized in the finite control (`stopQ`: first channel-1 query after a channel-0
   query). Before the attempt every answer is `[]` (begin impersonation, closed verifier channels).
2. At the attempt draw `c` (`ℓ` coins), answer `(j, c)` (`ansF`), store `cutW u` and `c`. A finish
   `(j, z)` is checked with the `Acc` arithmetic of `Def_Foundations_Schnorr_Machines` (under
   `LawsC.verify2` the won bit is `Acc`); cut `z` at the scalar width as in
   `Def_Foundations_SchnorrIDC_SimOracle` and prove domination instead of equality.
3. Erase `A`'s tapes (at most `time A` cells each), rewind the log, rerun `A` reading coins from
   the log until its blank end, then fresh coins (cslib-frontier's `replayWithOracle`,
   `Replay/WithOracle.lean`, is the closest controller; it halts when the coins run out, so it
   needs a fresh-coin continuation).
4. Run `finC`: both won, `c != c'`, then the extractor (`extWord`).

Generic machine kit nodes that would make this reusable: a coin-logging transformer (law: the
`runLog` of the program, log on a tape), a replay transformer (law: `runFrom`), and sequential
composition with erasure; constant overhead per simulated step.
