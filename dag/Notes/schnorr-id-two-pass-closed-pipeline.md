---
title: Schnorr identification - twoPass_machineC reduced to a closed simulator (twoPassClosed_exists) and a generic log/erase/replay pipeline (twoPass_pipeline)
refs: [theorem:Foundations.SchnorrID.twoPass_machineC, theorem:Foundations.CoinLog.twoPass_pipeline, theorem:Foundations.SchnorrID.twoPassClosed_exists, definition:Foundations_CoinLogPTM, definition:Foundations_SchnorrID_TwoPass, solution:Foundations_SchnorrID_twoPass_machineC/Sub_closedPipeline, note:schnorr-id-rewind-two-pass]
tags: [strategy]
---
## Why the coin log is done on a *closed* machine

A query step of a cslib-frontier machine (`Action.query o next`) cannot write a work tape, and the
coin of that step may choose `(o, next)`. A transformer that logs `A`'s coins while `A` still has
oracle channels must therefore spend an extra step on every query step, which breaks the exact
clock `A.time` of `progOf` (and the core inliners count *their source's* steps). On a **closed**
machine every step is an ordinary step: logging and replay piggyback on the source step, with no
extra steps, so clocks are unchanged. Hence: first inline `A` with its challenger into a closed
machine `N`, then log/replay `N`'s coins. Replaying `N`'s coins also replays the coins of the
inlined handler before the attempt; this is harmless because before the attempt the challenger is
deterministic (`orec_det`), and the challenge `c` drawn at the attempt comes after the stopping
state, so pass 2 draws it fresh.

## Proved: `Def_Foundations_CoinLogPTM` (generic, closed `MultiTapePTM k Bool S`)

* `logPTM M stop` (states `S × Bool`, `k + 1` tapes): writes each step's coin on the last tape
  until the first state in `stop`; `run_logPTM` (fixed coins), `logRun_prefix`, `eval_logPTM`.
* `replPTM M` (states `S`, `k + 1` tapes): coin = bit under the log head if not blank (head moves),
  else the fresh coin; `run_replPTM` (fixed coins, `mix L cs`), `mix_eq`, `map_mix_uniformList`,
  `eval_replPTM` (law = `M` on `L ++ uniform (T - |L|)`).
* **`twoPassC_eq`**: `twoPassC M stop T cfg` (pass 1 then pass 2 on pass 1's log tape) is
  `cs ← uniform T; cs' ← uniform (T - τ); (run (cs.drop τ) c_τ, run cs' c_τ)` with
  `L = logRun cs` (`τ = |L|`, `L = cs.take τ`) and `c_τ = run L cfg`: two continuations on
  independent coins from the configuration at the first stopping state — the machine-level
  `RewindKit.twoPass_eq`.
* Sizes: `descLen_ofPTM_logPTM_le` (`≤ 12 ·`), `descLen_ofPTM_replPTM_le` (`≤ 6 ·`), clocks equal.

## Sketch `Sub_closedPipeline` (proved from two open nodes)

`twoPass_machineC` with `K = Kx · Ky`, `e = ey`, from

1. **`Foundations.CoinLog.twoPass_pipeline`** (generic, `Kx`): for closed `N` (states `Fin n`),
   `stop`, `T` and a closed finisher `F`, a machine `B` with `cost B ≤ Kx · cost(ofPTM N T) · cost F`
   and `B.run x = twoPassC N stop T (N.initialConfig x) >>= fun cc => F.run (encodeTuple [out₁, out₂])`.
2. **`Foundations.SchnorrID.twoPassClosed_exists`** (`Ky`, `ey`): for every impersonator `A`, such
   `N, stop, T, F` with `cost(ofPTM N T) · cost F ≤ Ky · cost A · (w + ℓ + 1)^ey` and
   `twoPassOutC (some w) ≤ (twoPassC … >>= F.run …) w` on `g^α`.

## Plan for `twoPass_pipeline`

Tapes of `B`: `N`'s `k` tapes + log + unary clock + two output tapes + `F`'s tapes (+ input-buffer
tapes for `F`, cslib-frontier `inputFromTape`). Phases:

* clock preparation: `T` cells written by a digit counter (as `Inline.machineLin` /
  `Compose.DigitPrep.dprepTM`, `≤ Nat.size T + 6` states). Cost: `log T · 3^k ≤ max(T, 4k·3^k)`, and
  `descLen N ≥ 24 k 3^k`, so it stays linear in `cost N`;
* pass 1: `logPTM N stop` with `N`'s output redirected to output tape 1 (cslib-frontier
  `OutputToTape`), one clock cell per step (the clock is also a ruler of `T` cells);
* erase **in parallel**: all `k` heads move left `2T` cells, then right `4T` cells writing blanks
  (head `i` covers `[p_i - 2T, p_i + 2T] ⊇ [-T, T]`), so `6T` steps independent of `k` (a
  sequential erase would cost `k · T`, which is not linear in `cost N`); the heads are not returned
  to `0`: a run from blank tapes is translation invariant (lemma to prove); the input head returns
  to cell `1` (at most `T + 1` steps); log head back to cell `0`;
* pass 2: `replPTM N` (output to tape 2), clock rewound;
* finisher: `encodeTuple [o₁, o₂]` built on `F`'s input buffer, `F` simulated with its exact clock.
`time B = O(T) + F.time`, `descLen B = O(descLen N · descLen F)`.

## Plan for `twoPassClosed_exists`

`N` = `A` on its input `encodeTuple [paramsWord p, vk]` with the recording challenger inlined:

* input: `|paramsWord p| ≈ 2λ` is unbounded in `w + ℓ`, so `N` must not hard-wire it; `A` reads at
  most `A.time + 1` input cells, so `N` writes `(encodeTuple [paramsWord p, vk]).take (A.time + 1)`
  on a buffer with a digit counter (or keeps a virtual head with a counter) — cost linear in
  `cost A`; the core's `fixInput`/`inlineOracleInit` (states × `|w₀|`) would put `λ` in the cost;
* simulation of `A` step by step (as `relayPTM` of `Def_Foundations_InlineRelay`), the challenger
  answered in the control/tapes: before the attempt every answer is `[]`, `stopQ` is recognised in
  the finite control (first channel-1 query after a channel-0 query) — the **stopping states**;
* at the attempt: draw `c` (`ℓ` coins, after the stopping state), answer `(j, c)`, store `cutW u`, `c`;
  verifier finish `(j, z)`: the `Acc` arithmetic of `Def_Foundations_Schnorr_Machines` (reading the
  whole query is amortized against the steps `A` spent writing it; or cut at the scalar width with
  the domination argument of `Def_Foundations_SchnorrIDC_SimOracle`);
* output of `N`: `(won, c, z)`; `F` = `finC` + extractor (`extWord`).
The law link: `twoPassC_eq` (two continuations from the stopping configuration) against
`RewindKit.twoPass_eq` / `forkOutC_eq_twoPassOutC` (two continuations of the split at the attempt),
through the simulation relation of `N` and `A` (one simulated configuration ↔ `A`'s configuration
and the challenger state).
