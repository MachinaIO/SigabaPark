---
title: Schnorr identification machine parts - sim_wrapperC is expected to be false, the rewinding attacker plan
refs: [theorem:Foundations.SchnorrID.sim_wrapperC, theorem:Foundations.SchnorrID.sim_wrapperL, theorem:Foundations.SchnorrID.rewind_machineC, theorem:Foundations.SchnorrID.eav_specL, definition:Foundations_Impl_SchnorrIDC_EavL, definition:Foundations_Impl_SchnorrIDC_Spec]
tags: [strategy, dead-end]
---
## sim_wrapperC (and sim_wrapper) is expected to be false

`SimWrapper P p l t impl K e` bounds the wrapper by `K * cost A * (w + l + t + 1)^e`, without
`lambda = p.secBits`. The wrapper `B : Machine 3` gets the input `encodeTuple [paramsWord p, vk]`
with `paramsWord p = encodeTuple [unary lambda]`, so `vk` lies behind at least `lambda` cells.
If `lambda` exceeds `B`'s clock, `B` never reads `vk`, and its whole view of the direct challenger
(uniform challenges by `LawsC.verify1`, decisions only at the end) is independent of `alpha`. A
commitment and a response match a challenge `c' != 0` (with `c' < 2^l <= q`) for at most one
`alpha`, so such a `B` wins with probability at most `2^-l + 1/q` on average over `alpha`.

Counter-adversary (small group, e.g. `p = 11, q = 5, l = 1`): `A` fetches `m` transcripts, picks
one `(u_t, c, z)` with `c != 0`, recovers `alpha` from `g^z = u_t y^c` by a hard-wired search over
`Z_q`, and impersonates honestly; against `osim` it wins with probability `>= 1 - 2^-m` at every
`alpha`, and its cost does not depend on `lambda`. With `lambda > K cost(A) (w + l + t + 1)^e` and
the proved machines `implI` (which exist for every `lambda`), `SimWrapper` fails for every `K, e`.
A formal disproof needs a locality lemma (a machine whose clock is below `n` runs identically on
inputs agreeing on the first `n` cells) and a concrete `A : Machine 4`; it was not attempted.

Repair (`Def_Foundations_Impl_SchnorrIDC_EavL`): `SimWrapperL` with `(w + l + t + lambda + 1)^e`
(the honest machines already cost `costCI (w + t + l + lambda + 1)^dI`), `spec_eav_of_lawsL`, the
open node `sim_wrapperL`, and the end-to-end node `eav_specL` (explicit implementation cost
`costCI`, `dI`; sketch `Sub_lawsL` from `rewind_machineC` and `sim_wrapperL`).

## sim_wrapperL: route with the existing kits

`B = fwdMachine` (`Def_Foundations_InlineForward`) of a transformed `A`: forwarding routines for
`A`'s channels 1, 2, 3 (to `B`'s 0, 1, 2; channel 1 also sets a flag on the handler-state tape)
and a transcript routine for channel 0 (`[]` when the flag is set, otherwise sample `c` with `l`
coins, then the Schnorr simulator machine `Sim` of `Def_Foundations_Schnorr_Machines` through
`MRoutine.machPhase`, then reformat to `encodeTuple [u_t, c, z]`). Missing piece: the routine
needs `y`, but the handler state of `fwdMachine` starts at a fixed word. Needed kit: a
transformer `A+ : Machine 5` that first submits its own input on a new channel 4 (copy the input
to the query buffer, query, rewind the input head; cost `O(|x|)`, `|x| = O(w + lambda)`) and then
runs `A`; the channel-4 routine stores the query on the handler-state tape. The joint oracle has
state `(flag, y) x GameState` with the invariant `flag = impersonating`.

## rewind_machineC: no input-length obstacle, but a new rewinding kit is needed

`B : Machine` gets `P.elt alpha` (`w` bits) and may depend on `p`, so it can synthesize the first
`A.time + 2` cells of `A`'s input. No current kit rewinds an oracle machine. Plan: turn `A`'s coin
flips into queries on an extra channel (coin log in the handler state), run two copies of `A` on
disjoint tape sets, the second replaying the logged coins up to the attempt (the challenger is
deterministic before the attempt in the direct game), and answer the attempt and the finish
queries with `B`'s own arithmetic (uniform `c`, the `Acc` check, the extractor of
`Def_Foundations_Schnorr_Machines`). The fresh coins after the attempt must be independent between
the two continuations, as `forkOutC` requires; cslib-frontier's `exists_oracleReplay` replays all
coins and gives no explicit constants, so it does not fit directly.
