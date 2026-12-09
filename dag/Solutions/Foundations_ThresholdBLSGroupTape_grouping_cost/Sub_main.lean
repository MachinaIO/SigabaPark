import Definitions.Def_Foundations_ThresholdBLSGroupTape

open Foundations
open Foundations.ThresholdBLSGroupTape
open SigabaNeo SigabaNeo.Tape.Prog Turing Cslib RSAHashWires RSAHashStages ShamirRoot MerkleBounds

theorem solution : ∃ C e : ℕ,∀ (w : ℕ) (ns : List ℕ),
    (machine w ns).M.cost ≤ C*(w+ns.sum+ns.length+1)^e := by
  apply Foundations.ThresholdBLSGroupTape.uniform <;> assumption
