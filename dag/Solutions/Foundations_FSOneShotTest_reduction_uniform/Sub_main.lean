import Definitions.Def_Foundations_FSOneShotTest

open Foundations SigabaNeo Cslib
open Foundations.SigmaProtocol Foundations.ROM Foundations.FiatShamirROMProgramming Foundations.FSAdaptiveHybrid Foundations.FSOneShotTest
open scoped ENNReal

theorem solution (R : Relation) (p : SigmaProtocol.Params) (I : SigabaNeo.Impl SigmaProtocol.sig) (h : ROM.Params) (len : h.outLen=p.chalLen) (δ : ℝ≥0∞) (unpred : Unpredictable (R := R) p I δ)
    (fits : ∀ (x : R.X) (y : R.Y), R.rel x y → ∀ ts ∈ (commit p I x y).support,
      (address y ts.1).length ≤ h.maxInput)
    (A : Machine 2) (input : Word) (Q k : ℕ)
    (total : (A.machine.runOracle A.time input).IsQueryBounded Q)
    (proofs : OracleComp.IsCostBounded (Sum.elim (fun _ => 0) proofCost)
      (A.machine.runOracle A.time input) (2^k)) :
    (Crypto.Game.advantage (observed A input (handler R p I h false))
        (observed A input (handler R p I h true)) : ℝ≥0∞) ≤
      (2^k : ℕ)*(Q*δ)+(2^k : ℕ)*(Crypto.Game.advantage (oneShot R p I h A input k false)
        (oneShot R p I h A input k true) : ℝ≥0∞) := by
  rw [FSOneShotTest.same,FSOneShotTest.same]
  exact FSAdaptiveHybrid.reduction R p I h len δ unpred fits A input Q k total proofs
