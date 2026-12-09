import Definitions.Def_Foundations_ThresholdBLSStackProgram

open Foundations Foundations.ThresholdBLSStackProgram
open SigabaNeo SigabaNeo.Tape.Prog Cslib ShamirRoot MerkleBounds ThresholdBLSBudgetRules ThresholdBLSStackTape

theorem solution {ι : Type} (i : ι) (out : Term) (cs : List (Cmd ι)) (s t : State) (h : Steps i cs s t) (B : ℕ)
    (hb : (store s).length≤B) : ((compile i out cs B).M.run (store s))=PMF.pure (out.value t) := by
  exact Foundations.ThresholdBLSStackProgram.run i out cs s t h B hb
