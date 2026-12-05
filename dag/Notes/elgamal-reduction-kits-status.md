---
title: ElGamal (Theorem 11.5) reductions — status of the kits and a plan for the two handler kits
refs: [theorem:Foundations.ElGamal.reductions_exist, theorem:Foundations.ElGamalR.fetchKit_exists, theorem:Foundations.ElGamalR.encHandlerKit_exists, theorem:Foundations.ElGamalR.fwdHandlerKit_exists, theorem:Foundations.ElGamalR.preDDHKit_exists, theorem:Foundations.ElGamalR.preKDFKit_exists, definition:Foundations_ElGamal_Reduction, definition:Foundations_ElGamal_Assemble, definition:Foundations_ElGamal_Fetch, definition:Foundations_ElGamal_PreKits]
tags: [strategy, foundations, public-key-encryption, reduction, turing-machines]
---

## Where things stand

`Foundations.ElGamal.reductions_exist` has a sketch solution (`Sub_kits`). It follows from
`ElGamalR.reductions_of_kits` (`Def_Foundations_ElGamal_Assemble`) and five kit-existence nodes:

| node | status |
|---|---|
| `fetchKit_exists` | proved (`Def_Foundations_ElGamal_Fetch`, cost ≤ 111 · cost A) |
| `preKDFKit_exists` | proved (`Def_Foundations_ElGamal_PreKits`, `machQ`, cost ≤ KM X^4) |
| `preDDHKit_exists` | proved (`Def_Foundations_ElGamal_PreKits`, `machD`, cost ≤ KD X^10) |
| `encHandlerKit_exists` | **open** |
| `fwdHandlerKit_exists` | **open** |

The laws of the three wrappers were already proved from the kits
(`Def_Foundations_ElGamal_Reduction`). `Def_Foundations_ElGamal_Assemble` adds the cost bounds and
the polynomial bookkeeping: every factor is at most a numeric constant times `U^7`, with
`U = KC · X^DU` (KC the sum of the kits' constants, DU the sum of their exponents).

Fetch kit: no copy of the answer is needed. `A`'s input head is simulated directly by the answer
head of the fetched channel, using cslib's `clampMove` and a one-cell flag tape. The run then takes
exactly `A.time + 3` steps, which makes the cost factor constant. (A copying construction needs a
step count that does not depend on the answer length, so it needs about `N` straight-line states.
That gives about `N log N · cost A`, which does not meet the kit's `c (N+1)` bound.)

Pitfall: `Def_Foundations_StreamCipher_Post` and `Def_Foundations_StreamCipher_Machines` both
declare `Foundations.StreamCipher.postProg`, so no module can import both. For this reason the
kit constructions (which import `Def_Foundations_ElGamal_Machines`) and the assembly (which imports
the post-processor kit) are kept in separate modules, and the sketch imports only theorem nodes
and the assembly.

## Plan for the two open kits

Both kits need routines on the core's inlining layout (`layout q a st`: query 0, answer 1,
state 2, scratch 3…). No `Routine` or `FwdRoutine` in the DAG yet does more than the Prog-compiled
deterministic handler of `Def_Foundations_StreamCipher_Handler`.

1. **`fwdHandlerKit_exists`.** Channel 1: if the state is empty, draw `α, β` (`t` coins each,
   `R mod q`), compute `g^α, g^β` (the `coreA` arithmetic of `Def_Foundations_ElGamal_Machines`,
   mapped onto scratch tapes), write `view g^α` as the answer and `encodeTuple [view g^α, g^β]` as
   the state. Otherwise answer the first component of the state. This is a closed Prog routine
   with coins (`Routine.ofXProg`), lifted to a `FwdRoutine` that never queries.
   Channel 0 needs one host query. Use a three-phase `FwdRoutine` built from a Prog routine, a
   query step and a second Prog routine:
   * phase 1 validates the query with a length guard (valid queries have at most
     `4 · max msgLens + 2` bits, so the time is bounded by a constant clock) and copies it to the
     host's query buffer;
   * the query step;
   * phase 2 copies the host's answer (at most `TE e` bits) into `encodeTuple [g^β, c]`.

   Missing generic piece: a sequential-composition lemma for `FwdRuns`, in the style of
   `law_simExit` but with the host oracle.
2. **`encHandlerKit_exists`.** Same layout, but channel 0 has to *run the cipher's encryption
   machine* `e.machine enc` on `encodeTuple [pwC, k, m_b]` inside the routine. Missing generic
   piece: a **routine-from-machine embedding**. Given `M : Machine`, a routine with
   `M.tapes + c` scratch tapes reads `M`'s input from a scratch tape (cslib's `inputFromTape`;
   its oracle-preserving form is `MultiTapeMachine.inputFromTape`) and redirects `M`'s output to
   a scratch tape (cslib `outputToTape`, as in the core's `Machine.andThen`). It runs `M` under a
   clock of exactly `M.time` steps (the core's `DigitPrep` counter, or straight-line padding) and
   then erases `M`'s work tapes within `M.time` cells. Specification: `RunsIn` with law
   `M.run w`. The bounds follow from `3^M.tapes ≤ descLen M ≤ Cipher.cost e ≤ X`. Then compose:
   Prog parse/validate → embedded `E_s` → Prog `dec1` and output glue. Sequential composition of
   closed routines is easy compared with the `FwdRoutine` version.

An alternative to the second kit was considered and rejected: computing `c` before `A` runs. `c`
depends on `m_b`, which is only known when `A` makes its query, so the handler must run `E_s`.
