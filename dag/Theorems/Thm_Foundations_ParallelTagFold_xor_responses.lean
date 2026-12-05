import Definitions.Def_Foundations_ParallelTagFold

set_option maxHeartbeats 1200000
open Foundations
open Cslib SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Turing
open GlueP ElGamalM GGMHM
open IndexedParityTape (Blk zeroW step xor)
open Foundations.ParallelTagFold

theorem Foundations.ParallelTagFold.xor_responses (p : PRG.Params) (n t : ℕ) (hp : p.outLen=t*n) (f : Fin t → Blk n) :
    (machine p n t).run (PRG.challengeWord p ((List.ofFn f).flatMap PRF.funWord)) =
      PMF.pure (PRF.funWord (List.ofFn f).sum) := by
  sorry
