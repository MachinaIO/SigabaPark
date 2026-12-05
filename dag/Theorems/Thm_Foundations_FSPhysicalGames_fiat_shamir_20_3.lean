import Definitions.Def_Foundations_FSPhysicalGames

open Foundations
open SigabaNeo Cslib Probability ROM SigmaProtocol FiatShamirROMProgramming
open scoped ENNReal
open Foundations.FSPhysicalGames

theorem Foundations.FSPhysicalGames.fiat_shamir_20_3  : ∃ Kr dr Ks ds : ℕ,∀ (R : Relation) (p : SigmaProtocol.Params)
    (I : SigabaNeo.Impl SigmaProtocol.sig) (C : Machine) (h : ROM.Params) (A : Machine 2)
    (w : Word) (qp qh : ℕ) (δ : ℝ≥0∞), FSNativeAdmission.Decides R C A.time → SpecialHVZK R p I →
    h.outLen=p.chalLen → Unpredictable (R:=R) p I δ →
    (∀ x y,R.rel x y → ∀ ts∈(commit p I x y).support,(address y ts.1).length≤h.maxInput) →
    OracleComp.IsCostBounded (Sum.elim (fun _ => 0) proofCost) (A.machine.runOracle A.time w) qp →
    OracleComp.IsCostBounded (Sum.elim (fun _ => 0) FSBookQueryBound.publicCost) (A.machine.runOracle A.time w) qh →
    (honest R p I C h A).cost≤Kr*(2*resources R p I C h A+1)^dr ∧
    (FSBookQueryBound.run R p I C h A).cost≤Ks*(resources R p I C h A+1)^ds ∧
    CloseTo ((honest R p I C h A).run w) ((FSBookQueryBound.run R p I C h A).run w)
      ((qp : ℝ≥0∞)*((qp+qh : ℕ)*δ)) := by
  sorry
