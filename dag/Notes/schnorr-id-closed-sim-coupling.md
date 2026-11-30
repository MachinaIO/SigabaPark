---
title: Schnorr identification - twoPassClosed_exists reduced to a coupling (closedSim_exists) and an extraction finisher (extFinisher_exists)
refs: [theorem:Foundations.SchnorrID.twoPassClosed_exists, theorem:Foundations.SchnorrID.closedSim_exists, theorem:Foundations.SchnorrID.extFinisher_exists, definition:Foundations_CoinLog_StopRun, definition:Foundations_SchnorrID_ClosedSim, solution:Foundations_SchnorrID_twoPassClosed_exists/Sub_main, note:schnorr-id-two-pass-closed-pipeline]
tags: [strategy]
---
## What is proved

* `Def_Foundations_CoinLog_StopRun`: `twoPassC_eq_stopRun` — the machine two-pass experiment is
  `stopRun` (run until the first stopping state / halt / end of clock, with the steps left) followed
  by two independent continuations `pairLaw` (the logged prefix is a stopping time).
* `Def_Foundations_SchnorrID_ClosedSim`: won data `wd`, the simulator output code `wdec`
  (`encodeTuple [c, z]`), `finC_eq`, `good_of_resume` (under `LawsC` a won pass has an `ℓ`-bit
  challenge and a scalar response `< q`, from `acc_of_answerC`), `pair_le`, and
  **`twoPassOutC_le_of_closedSim`**: `ClosedSim` + `FinSpec` give the domination of
  `twoPassClosed_exists`.
* `Sub_main` (sketch): `twoPassClosed_exists` with `K = K₁ K₂`, `e = e₁ + e₂` from the two open
  nodes below.

## Open node `closedSim_exists` (the simulation only; no logging, no second pass)

`N` = `A` with its input `(encodeTuple [paramsWord p, g^α]).take (A.time + 1)` and the recording
challenger inlined (plan of `note:schnorr-id-two-pass-closed-pipeline`). What must be shown is a
coupling `J` of `Split.splitRun (recO orec stopQ) (stopR stopQ) (progOf …)` with
`CoinLog.stopRun N stop T`: the natural one is the joint law of (A's configuration and challenger
state at the attempt, N's configuration at its stopping state) obtained by running both on the same
coins (before the attempt the challenger is deterministic, `orec_det`, so N's prefix coins are A's
coins). From each coupled pair the requirement is only a **domination of won data**
(`P[A's continuation is won with (c, z)] ≤ P[N's continuation outputs encodeTuple [c, z]]`), so
the cut of long verifier-finish queries (answered `[]`, as in
`Def_Foundations_SchnorrIDC_SimOracle`) is allowed: under `LawsC` a long finish never accepts, and
a run won against the original challenger is won with the same `(c, z)` against the cut one.
N may output anything that does not decode (`wdec = none`) when not won.

## Open node `extFinisher_exists`

`F` parses `encodeTuple [encodeTuple [c, z], encodeTuple [c', z']]` (nested frames, total length
`O(ℓ + w)`) and runs Schnorr's Sigma extractor core (`SchnorrM.coreE`: `Δα · Δc^{q-2} mod q`,
`ext_value`) — `setupE` reads a flat `encodeTuple [pw, Y, T, C, Z, C', Z']`, so only the parsing
setup changes (unframe the two outer frames onto scratch tapes, then `rd` the four words). The cost
is `O((w + ℓ + 1)^4)` as for the Sigma machines, without `λ` (no parameter word).
