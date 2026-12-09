import Definitions.Def_Foundations_ThresholdBLSProductCost

open Foundations
open Foundations.ThresholdBLSProductCost
open SigabaNeo SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo Cslib NumberKit MerkleBounds
open ThresholdBLSProductMatrix GenericThresholdSig

theorem solution : ∃ C e : ℕ,∀ i : Input,(machine i.w i.fs).cost≤C*(size i+1)^e := by
  apply Foundations.ThresholdBLSProductCost.uniform <;> assumption
