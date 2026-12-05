import Definitions.Def_Foundations_FSOnePortCost
import Definitions.Def_Foundations_FSGuestInput

/-! # ROM hybrid bound from the computational-HVZK experiment
The two challenge worlds use the same physical one-port adversary on the
protocol parameter word while the guest sees its hardwired original input. The programming term is charged for every guessed
proof, and the computational term uses the bit bound at that machine's cost. -/
namespace Foundations.FSAdaptiveBits
open Cslib SigabaNeo ROM SigmaProtocol FiatShamirROMProgramming FiatShamirROMComputational FSAdaptiveHybrid FSOnePortClient
open scoped ENNReal
noncomputable def observe {σ : Type} (m : PMF (Word × σ)) := m.map fun r => decide (r.1=[true])
private theorem one {σ : Type} (m : PMF (Word × σ)) :
    ((observe m) true).toReal=outputsOne m := by
  rw [←PMF.toOuterMeasure_apply_singleton,observe,PMF.toOuterMeasure_map_apply]
  unfold outputsOne prob
  congr 2
  ext v;simp

variable (R : Relation) (p : SigmaProtocol.Params) (I : SigabaNeo.Impl SigmaProtocol.sig) (h : ROM.Params)
noncomputable def adversary (w : Word) (K : Parts) (A : Machine 2) (k : ℕ) := FSGuestInput.machine w (FSOnePortClient.machine K (FSRandomDispatch.machine k 0 A))

theorem equal (w : Word) (K : Parts) (A : Machine 2) (k : ℕ) (b : Bool)
    (ok : Laws R p I h K (FSRandomDispatch.machine k 0 A).time) :
    observe (chvzkExp R p I b (adversary w K A k))=FSAdaptiveMachine.game R p I h A w k b := by
  unfold observe chvzkExp adversary FSAdaptiveMachine.game
  rw [FSGuestInput.law,run R p I h K _ ok,PMF.map_comp];rfl

theorem bound (w : Word) (K : Parts) (A : Machine 2) (Q k : ℕ) (len : h.outLen=p.chalLen)
    (δ : ℝ≥0∞) (unpred : Unpredictable (R := R) p I δ)
    (fits : ∀ (x : R.X) (y : R.Y), R.rel x y → ∀ ts ∈ (commit p I x y).support,(address y ts.1).length≤h.maxInput)
    (total : (A.machine.runOracle A.time w).IsQueryBounded Q)
    (proofs : OracleComp.IsCostBounded (Sum.elim (fun _ => 0) proofCost)
      (A.machine.runOracle A.time w) (2^k))
    (ok : Laws R p I h K (FSRandomDispatch.machine k 0 A).time) (security : SpecialCHVZK R p I) :
    (Crypto.Game.advantage (observed A w (handler R p I h false)) (observed A w (handler R p I h true)) : ℝ≥0∞) ≤
      (2^k : ℕ)*(Q*δ)+(2^k : ℕ)*ENNReal.ofReal (Real.sqrt ((adversary w K A k).cost/(2:ℝ)^p.secBits)) := by
  apply (FSAdaptiveMachine.security R p I h len δ unpred fits A w Q k total proofs).trans
  apply add_le_add le_rfl
  apply mul_le_mul' le_rfl
  rw [←equal R p I h w K A k false ok,←equal R p I h w K A k true ok]
  apply (ENNReal.le_ofReal_iff_toReal_le (by finiteness) (Real.sqrt_nonneg _)).mpr
  simp only [ENNReal.coe_toReal,Crypto.Game.coe_advantage,Crypto.Game.coe_succProbability,one]
  have sb := security.2 (adversary w K A k)
  unfold IndistBits at sb
  apply (Real.le_sqrt (abs_nonneg _) (by positivity)).mpr
  rw [sq_abs]
  exact (le_div_iff₀ (by positivity)).mpr (by linarith)
end Foundations.FSAdaptiveBits
