import Definitions.Def_Foundations_ThresholdBLSOwnerMask

open Foundations Foundations.ThresholdBLSOwnerMask
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Turing Cslib GlueP GGMHM
open ThresholdBLSRuntimeGroups (Word schedule)

theorem Foundations.ThresholdBLSOwnerMask.source_owner_mask (owners rows : ℕ) (data : List (ℕ × Bool)) (hn : data.length≤owners) (hr : (data.map Prod.fst).sum≤rows) :
    (machine owners rows).run (encodeTuple [schedule (data.map Prod.fst),data.map Prod.snd])=
      PMF.pure (data.flatMap (fun p => List.replicate p.1 (!p.2))) := by
  sorry
