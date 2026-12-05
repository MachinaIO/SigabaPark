import Definitions.Def_Foundations_FSHVZKDispatch
import Definitions.Def_Foundations_FSDispatchCost

/-! # Single clocked adaptive computational-HVZK client in the ROM
The dispatched client samples its own private pivot and invokes the shared
service without supplying it a pivot or a call count. Its output realizes the
adjacent-game average. The service retains the ROM and one-use challenger
state. The bound below charges the client's description and clock. -/
namespace Foundations.FSAdaptiveMachine
open Cslib SigabaNeo ROM SigmaProtocol FiatShamirROMProgramming FiatShamirROMComputational FSAdaptiveHybrid
open scoped ENNReal
variable (R : Relation) (p : SigmaProtocol.Params) (I : SigabaNeo.Impl SigmaProtocol.sig) (h : ROM.Params)
noncomputable def game (A : Machine 2) (w : Word) (k : ℕ) (b : Bool) :=
  ((FSRandomDispatch.machine k 0 A).runWith (FSHVZKDispatch.service R p I h b) w (empty,false)).map fun r => decide (r.1=[true])

theorem eq_test (A : Machine 2) (w : Word) (k : ℕ) (b : Bool) :
    game R p I h A w k b=uniformTest R p I h A w k b := by
  rw [← FSOneShotTest.same,game,FSRandomDispatch.law,PMF.map_bind,FSOneShotTest.oneShot]
  apply congrArg (PMF.bind _);funext i
  exact FSHVZKDispatch.fixed R p I h b i.val A w

theorem security (len : h.outLen=p.chalLen) (δ : ℝ≥0∞) (unpred : Unpredictable (R := R) p I δ)
    (fits : ∀ (x : R.X) (y : R.Y), R.rel x y → ∀ ts ∈ (commit p I x y).support,
      (address y ts.1).length ≤ h.maxInput)
    (A : Machine 2) (input : Word) (Q k : ℕ)
    (total : (A.machine.runOracle A.time input).IsQueryBounded Q)
    (proofs : OracleComp.IsCostBounded (Sum.elim (fun _ => 0) proofCost)
      (A.machine.runOracle A.time input) (2^k)) :
    (Crypto.Game.advantage (observed A input (handler R p I h false))
        (observed A input (handler R p I h true)) : ℝ≥0∞) ≤
      (2^k : ℕ)*(Q*δ)+(2^k : ℕ)*(Crypto.Game.advantage (game R p I h A input k false)
        (game R p I h A input k true) : ℝ≥0∞) := by
  simpa only [eq_test] using reduction R p I h len δ unpred fits A input Q k total proofs
end Foundations.FSAdaptiveMachine
