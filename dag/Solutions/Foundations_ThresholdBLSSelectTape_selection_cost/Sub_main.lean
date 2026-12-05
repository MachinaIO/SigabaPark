import Definitions.Def_Foundations_ThresholdBLSSelectTape

open Foundations
open Foundations.ThresholdBLSSelectTape
open SigabaNeo SigabaNeo.Tape.Prog Turing Cslib RSAHashWires RSAHashStages ShamirRoot MerkleBounds
open ThresholdBLSSource

theorem solution : ∃ C e : ℕ,∀ (A : Machine) (input : W) (L : ℕ),
    (machine A input L).M.cost≤C*(A.cost+input.length+L+1)^e := by
  apply Foundations.ThresholdBLSSelectTape.uniform <;> assumption
