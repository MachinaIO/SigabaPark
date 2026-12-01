import Definitions.Def_Foundations_BLSAggregateTotal

open Foundations SigabaNeo Cslib ROM Pairing BLSArithmetic BLSRecognition BLSAggregateTotal
open BLSAggregateHost (ops)

theorem Foundations.BLSAggregateTotal.closed_machine_cost  : ∃ k e : ℕ, ∀ {J : Type} [Fintype J] [DecidableEq J]
    (G : Certified.Params) (c : J ↪ Word) (K : Subgroup G) (R : Message c) (T : Transfer G)
    (pop : Bool) (Q t L M : ℕ) (A : Machine (ops pop)), (BLSClosedAggregate.machine G c K R T pop Q t L M A).cost ≤
      k*(resources G c K R T pop Q t L M A+1)^e := by
  sorry
