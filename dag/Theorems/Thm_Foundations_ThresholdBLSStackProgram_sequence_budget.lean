import Definitions.Def_Foundations_ThresholdBLSStackProgram

open Foundations Foundations.ThresholdBLSStackProgram
open SigabaNeo SigabaNeo.Tape.Prog Cslib ShamirRoot MerkleBounds ThresholdBLSBudgetRules ThresholdBLSStackTape

theorem Foundations.ThresholdBLSStackProgram.sequence_budget {ι : Type} (z b : ι → ℕ) (out : Term) (cs : List (Cmd ι)) (h : ∀ c∈cs,Bounded z c) (hb : Poly z b) :
    Poly z (fun i => (compile i out cs (b i)).bound) := by
  sorry
