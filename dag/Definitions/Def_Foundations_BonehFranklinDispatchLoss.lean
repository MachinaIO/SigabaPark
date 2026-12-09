import Definitions.Def_Foundations_BonehFranklinDispatchTicket
import Definitions.Def_Foundations_BonehBoyenHybridBudget

/-! A two-sided probability error is necessary when subtracting real and
ideal acceptance probabilities. Both the reserved-index draw and the
adaptive port draws enter the explicit native privacy bound. -/
namespace Foundations.BonehFranklin.DispatchLoss
open SigabaNeo Cslib IndexedSimulator
open scoped ENNReal
theorem bernoulli {D E : PMF Bool} (c : ℝ≥0∞) (hc : c≤1) (h : BLSOnlineLoss.Dominates c D E) :
    |(D true).toReal-(E true).toReal|≤1-c.toReal := by
  have mass (μ : PMF Bool) : (μ false).toReal+(μ true).toReal=1 := by
    have tot := μ.tsum_coe
    rw [tsum_fintype,Fintype.sum_bool] at tot
    have eq := congrArg ENNReal.toReal tot
    simpa [ENNReal.toReal_add (PMF.apply_ne_top μ false) (PMF.apply_ne_top μ true),add_comm] using eq
  have bound (b : Bool) := ENNReal.toReal_mono (PMF.apply_ne_top E b) (h b)
  simp only [ENNReal.toReal_mul] at bound
  have non := ENNReal.toReal_nonneg (a:=D true)
  have non' := ENNReal.toReal_nonneg (a:=D false)
  have one : c.toReal≤1 := by simpa using ENNReal.toReal_mono ENNReal.one_ne_top hc
  rw [abs_le]
  constructor <;> nlinarith [mass D,mass E,bound false,bound true,mul_nonneg (sub_nonneg.mpr one) non,
    mul_nonneg (sub_nonneg.mpr one) non']

noncomputable def slack (n t : ℕ) := 1-((BLSBoundedReduction.keep t)^(n+1)).toReal
noncomputable def trial (P : CP) (p : IBE.Params) (C : Components) (A : Machine 3) (t : ℕ) (b f : Bool) :=
  prob (DispatchTicket.game P p C b A t f) DispatchTicket.hits

theorem error (P : CP) (p : IBE.Params) (C : Components) (A : Machine 3) (t : ℕ) (b f : Bool) :
    |NativeGap.dh P p C A b f-trial P p C A t b f|≤slack A.time t := by
  classical
  have h := BLSOnlineLoss.map (DispatchTicket.mass P p C b A t f) (fun z => decide (DispatchTicket.hits z))
  have e := bernoulli _ (pow_le_one₀ zero_le (BLSBoundedReduction.keep_le t)) h
  simp only [PMF.map_comp,←PMF.toOuterMeasure_apply_singleton,PMF.toOuterMeasure_map_apply] at e
  have e₁ : ((fun z => decide (DispatchTicket.hits z)) ∘ Prod.map id (StoppedDispatch.pack P)) ⁻¹' {true} =
      {z | NativeGap.hit z} := by ext z;change decide (NativeGap.hit z)=true ↔ NativeGap.hit z;exact decide_eq_true_iff
  have e₂ : (fun z => decide (DispatchTicket.hits z)) ⁻¹' {true} = {z | DispatchTicket.hits z} := by ext;simp
  rw [e₁,e₂] at e;exact e

theorem native (P : CP) (p : IBE.Params) (C : Components) (A : Machine 3) (H t : ℕ)
    (params : C.kdfParams=KDFHybrid.params P H C.cipherParams.keyLen)
    (messages : ∀ m,IBE.IsMsg p m → Cipher.IsMsg C.cipherParams m) :
    |(outputsOne (privacyExp P.val p C false A)-outputsOne (privacyExp P.val p C true A))-
      BonehBoyen.HybridBudget.signed (A.time+1) (A.time+1) (trial P p C A t)
        (NativeGap.key P p C A H) (NativeGap.cipher P p C A)| ≤
      4*((A.time+1:ℕ):ℝ)*slack A.time t := by
  rw [BonehBoyen.HybridBudget.private_gap P p C A H params messages]
  let n := ((A.time+1:ℕ):ℝ)
  let Δ := fun b f => NativeGap.dh P p C A b f-trial P p C A t b f
  have h (b f) : |Δ b f|≤slack A.time t := error P p C A t b f
  have s : |Δ false false-Δ false true-(Δ true false-Δ true true)| ≤ 4*slack A.time t := by
    have ll := abs_le.mp (h false false)
    have lr := abs_le.mp (h false true)
    have rl := abs_le.mp (h true false)
    have rr := abs_le.mp (h true true)
    rw [abs_le];constructor <;> linarith
  have eq : BonehBoyen.HybridBudget.signed (A.time+1) (A.time+1) (NativeGap.dh P p C A) (NativeGap.key P p C A H) (NativeGap.cipher P p C A)-
      BonehBoyen.HybridBudget.signed (A.time+1) (A.time+1) (trial P p C A t) (NativeGap.key P p C A H) (NativeGap.cipher P p C A)=
      n*(Δ false false-Δ false true-(Δ true false-Δ true true)) := by unfold BonehBoyen.HybridBudget.signed;dsimp [n,Δ];ring
  rw [eq,abs_mul,abs_of_nonneg (by dsimp [n];positivity : 0≤n)]
  exact (mul_le_mul_of_nonneg_left s (by dsimp [n];positivity)).trans_eq (by ring)
end Foundations.BonehFranklin.DispatchLoss
