import Definitions.Def_Foundations_BLSAggregateBounded

open SigabaNeo Foundations Foundations.ROM Foundations.BLSAggregateBounded

theorem Foundations.BLSAggregateBounded.bounded_adaptive_challenger {I : Type} [Fintype I] [DecidableEq I] (P : Pairing.Certified.Params) (code : I ↪ Word)
    (pop : Bool) (Q N : ℕ) (T : BLSArithmetic.Transfer P) (hn : N<P.val.q)
    (A : Machine (if pop then 3 else 2)) :
    prob (BLSAggregateROM.experiment P code pop Q N A) (BLSMarking.eligible Q) ≤
      2.721*((Q:ℝ)+1)*((success P code pop Q N (BLSBoundedReduction.precision (A.time*2+3*N)) T A) true).toReal := by
  sorry
