---
title: Schnorr identification - sim_wrapperL reduced to its handler routines (simRoutines_exist); status of rewind_machineC
refs: [theorem:Foundations.SchnorrID.sim_wrapperL, theorem:Foundations.SchnorrID.simRoutines_exist, theorem:Foundations.SchnorrID.rewind_machineC, definition:Foundations_InputSubmit, definition:Foundations_SchnorrIDC_SimOracle, definition:Foundations_SchnorrIDC_SimWrap, solution:Foundations_SchnorrID_sim_wrapperL/Sub_routines, note:schnorr-id-machine-parts]
tags: [strategy]
---
## What is proved

* `Def_Foundations_InputSubmit`: the generic transformer `InSubmit.submit A N : Machine (ops + 1)`
  (copy the input to the last channel's buffer, query, rewind, run `A`), law `runWith_submit` on
  inputs of length `N`, `cost ≤ (2N + 39) cost A`.
* `Def_Foundations_SchnorrIDC_SimOracle`: the joint oracle `ojS` (state `(flag, stored input)`,
  encoding `encSt (f, x) = f :: x`), and under `LawsC`:
  `osim_le_omod` (domination: a verifier-finish query longer than `kFin` never accepts, so it
  changes nothing or closes the only attempt, a dead state), `omod_eq_ojR` (exact simulation with
  the reachable-state invariant `HI`: at most one verifier, stored as `vstOf (cutW u) c`),
  `win_le_ojR`, `ojS_inv`.
* `Def_Foundations_SchnorrIDC_SimWrap.simWrapperL_of_routines`: `SimWrapperL` with
  `K = 47 Kr`, `e = er + 1` from routines realizing `ojS`; `B = fwdMachine Hf (submit A nIn) [false] Q lAns`.
* Sketch `Sub_routines` of `sim_wrapperL` from the open node `simRoutines_exist`.

**Why the cuts.** `fwdMachine` charges every query its routine's worst-case clock `Q`, so a
routine must not read a whole query of unbounded length. Begin impersonation ignores its word;
verifier open only needs the first `w + 1` bits (`cutW_take`); verifier finish cannot be emulated
exactly with bounded lookahead (a long valid finish closes the attempt, a long malformed one does
nothing), hence the domination argument with `omod` instead of an equality.

## Open: `simRoutines_exist` (plan)

Layout of `Def_Foundations_EtM_RedCore` with `Mc` the Schnorr simulator machine
`SchnorrM.SchnorrImpl.impl P p' t` at `SigmaProtocol.Alg.simulate` (`p'` with `chalLen = ℓ`;
law `law_simulate`): every store is `G q v`.

* `4`: `takePhase (nIn)` then a view program writing `flag :: taken` on view `2` (answer `[]`).
* `1`: view program setting the first bit of view `2`; `queryPhase 0` on the empty word with
  `lim = lAns`.
* `2`: `takePhase (w)`, `queryPhase 1` of `frame (taken) ++ 1^lAns`.
* `3`: `takePhase (kFin)`, branch on "taken has more than `kFin` bits": answer `[]`, else
  `queryPhase 2`.
* `0`: branch on the flag bit; else drop the fixed frame `frame (paramsWord p)` of the stored word,
  unframe `w` bits (`y`), draw `c` (`coinsAt`, `ℓ` coins), write
  `encodeTuple [paramsWord' , y, c]` on view `40`, `machPhase Mc`, reformat the output
  `encodeTuple [u_t, z]` to `encodeTuple [u_t, c, z]`, cut to `lAns`. `tr x` is defined as the law
  of this routine's answer (so malformed stored words need no analysis), and
  `tr (encodeTuple [params, g^α]) = simTr α` follows from `law_simulate`.
* Cost: `linDescFactor` is polynomial in the routines' state counts (`machStates_le`:
  `≤ 20 cost(Mc)^2`, `cost(Mc) ≤ costC X^4`), `Q` polynomial in `X = w + ℓ + t + λ + 1`; the tape
  count is a constant, so `fwdFactor0 Hf Q lAns 1 * wsFactor 1 ≤ Kr X^er` with explicit `Kr, er`
  as in `Def_Foundations_EtM_RedCost`.

## `rewind_machineC`: not started

Plan unchanged from `schnorr-id-machine-parts`: a new rewinding kit (coins as queries on an extra
channel with a coin log in the handler state, two copies of `A` on disjoint tapes, replay of the
logged coins up to the attempt, independent fresh coins after), then the `Acc` check and the
extractor of `Def_Foundations_Schnorr_Machines`. The same cut issue appears: the replayed copy's
queries must be answered from the log in bounded time per query.
