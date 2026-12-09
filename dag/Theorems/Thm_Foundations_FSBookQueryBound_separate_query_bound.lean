import Definitions.Def_Foundations_FSBookQueryBound

open Foundations
open SigabaNeo Cslib ROM SigmaProtocol FiatShamirROMProgramming Probability FSClosedSimulation
open FSNativeAdmission MerkleBounds
open scoped ENNReal
open Foundations.FSBookQueryBound

theorem Foundations.FSBookQueryBound.separate_query_bound  : ∃ K d : ℕ,∀ (R : Relation) (p : SigmaProtocol.Params)
    (I : SigabaNeo.Impl SigmaProtocol.sig) (C : Machine) (h : ROM.Params) (A : Machine 2)
    (w : Word) (qp qh : ℕ) (δ : ℝ≥0∞), Decides R C A.time → SpecialHVZK R p I →
    h.outLen=p.chalLen → Unpredictable (R:=R) p I δ →
    (∀ x y,R.rel x y → ∀ ts∈(commit p I x y).support,(address y ts.1).length≤h.maxInput) →
    OracleComp.IsCostBounded (Sum.elim (fun _ => 0) proofCost) (A.machine.runOracle A.time w) qp →
    OracleComp.IsCostBounded (Sum.elim (fun _ => 0) publicCost) (A.machine.runOracle A.time w) qh →
    (run R p I C h A).cost ≤ K*(resources R p I C h A+1)^d ∧
    CloseTo ((A.runWith (handler R p I h false) w empty).map Prod.fst) ((run R p I C h A).run w)
      ((qp : ℝ≥0∞)*((qp+qh : ℕ)*δ)) := by
  sorry
