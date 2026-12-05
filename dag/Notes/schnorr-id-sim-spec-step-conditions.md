---
title: Schnorr identification - closedSim_exists reduced to deterministic step conditions (simSpec_exists)
refs: [theorem:Foundations.SchnorrID.closedSim_exists, theorem:Foundations.SchnorrID.simSpec_exists, definition:Foundations_StopSim, definition:Foundations_SchnorrID_SimSpec, definition:Foundations_SchnorrID_SimSpecOracle, solution:Foundations_SchnorrID_closedSim_exists/Sub_main, note:schnorr-id-closed-sim-coupling]
tags: [strategy]
---
## What is proved

* `Def_Foundations_StopSim` (generic, no primitive): the program `progC M f c` of an oracle PTM
  from a configuration, its one-step unfolding for `Split.splitRun` and `runWith`; for a closed PTM
  `N`, coin-independent paths `DetPath` and their effect on `CoinLog.stopRun` / `contLaw`;
  **`coupling_of_preSim`** (matched steps with the same coin before the stopping point give the
  coupling of the split run with the stopped run) and **`dom_of_postSim`** (matched steps give the
  domination of an observation of the run by an observation of `N`'s continuation).
* `Def_Foundations_SchnorrID_SimSpec`: the step specification `SimSpec` and
  **`closedSim_of_simSpec`** (`SimSpec` gives `ClosedSim`).
* `Def_Foundations_SchnorrID_SimSpecOracle`: the challenger's answers on the reachable states as
  point masses of explicit functions (`recO_preSt`, `stopR_preSt`, `updFC_preSt`, `orec_postSt`
  with `postAns`, under `LawsC`).
* `Sub_main` of `closedSim_exists`: from the open node `simSpec_exists` (same `K`, `e`).

## Open node `simSpec_exists` (purely deterministic)

Build `N` and relations `Rel`, `Rel2 c`. Suggested invariants:

* `Rel cA f s cN t`: `s = preSt imp` with `imp` in `N`'s control; `N`'s control holds `A`'s state;
  `A`'s work tapes, answer tapes (all answers before the attempt are `[]`) and query buffers are
  tracks of `N`; `A`'s input head position `p ≤ A.time - f + 1` is mirrored by the head of a tape
  holding `(inA P p α).take (A.time + 1)` (it agrees with `inA` on every cell `A` can reach:
  `inA = frame (frame (unary λ)) ++ frame vk`, i.e. `(TTTT)^λ TFF frame(vk)`, written with a digit
  counter for `min λ (A.time/4 + 2)` blocks, then `TFF`, then `frame` of `N`'s own input `P.elt α` (its equality with `vkOf P α` is to be checked),
  and a unary clock with `f` cells; `t` at least the remaining cost.
* stopping states: the channel-`1` query state with `imp = true` (`stopR_preSt`); from there `ℓ`
  coin steps write `c` (a ruler of `ℓ` cells), then deterministic steps install the answer
  `encodeTuple [[], c]` on channel `1`'s answer track, store `cutW u` (and whether `|u| = w`), and
  reach a `Rel2 c` configuration with state `postSt P u c true none`.
* `Rel2 c`: as `Rel`, plus `(pend, wz)` (`postSt`); a channel-`2` query is parsed (`finZ`:
  `w = false :: frame z`) in time linear in `|w|` (amortized against `A`'s writing), `Acc` is
  computed once (the arithmetic of `Def_Foundations_Schnorr_Machines`, `O((w+ℓ+1)^4)`), the answer
  `postAns` written; at the end (`A` halts or its clock is used up) `N` writes `encodeTuple [c, z]`
  if `wz = some z` and halts.
