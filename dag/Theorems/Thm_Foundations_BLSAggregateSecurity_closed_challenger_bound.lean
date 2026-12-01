import Definitions.Def_Foundations_BLSAggregateSecurity

open Foundations SigabaNeo Cslib ROM Pairing BLSGroupROM BLSArithmetic BLSRecognition BLSAggregateROM BLSAggregateClient BLSClosedAggregate
open BLSAggregateHost (ops)

theorem Foundations.BLSAggregateSecurity.closed_challenger_bound {I : Type} [Fintype I] [DecidableEq I] (P : Certified.Params) (code : I ↪ Word) (K : Subgroup P) (R : Message code) (T : Transfer P) (pop : Bool) (Q L M : ℕ) (A : Machine (ops pop)) (bound : ∀ i,(code i).length≤L) (hq : M<P.val.q) :
    prob (experiment P code pop Q M A) (BLSMarking.eligible Q) ≤
      2.721*((Q:ℝ)+1)*((success P code K R T pop Q (BLSBoundedReduction.precision (A.time*2+3*M)) L M A) true).toReal := by
  sorry
