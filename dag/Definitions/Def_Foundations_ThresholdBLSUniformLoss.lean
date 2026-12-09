import Definitions.Def_Foundations_ThresholdBLSGroupedClosed
import Definitions.Def_Foundations_ThresholdBLSShamirClosed

/-! Fix the sampler at one more round than the public dimension cap. The ordinary forgery
probability then bounds the original threshold forgery probability up to a factor of two. -/
namespace Foundations.ThresholdBLSUniformLoss
open SigabaNeo Cslib Pairing ThresholdBLSLinear ThresholdBLSSource Probability.PMF
theorem half (d : ℕ) : (1/2:ℝ)≤ThresholdBLSCoins.survival (d+1)^d := by
  let f : ℝ := (1/2:ℝ)^(d+1)
  have hf : f≤1 := pow_le_one₀ (by norm_num) (by norm_num)
  have bern := one_add_mul_le_pow (a:=-f) (by linarith) d
  have hd : (d:ℝ)≤(2:ℝ)^d := by exact_mod_cast (Nat.lt_two_pow_self (n:=d)).le
  have p : (d:ℝ)*f≤1/2 := by
    change (d:ℝ)*(1/2:ℝ)^(d+1)≤1/2
    rw [div_pow,one_pow,pow_succ,mul_one_div]
    apply (div_le_iff₀ (by positivity)).2
    linarith
  unfold ThresholdBLSCoins.survival
  change (1/2:ℝ)≤(1 + -f)^d
  linarith

theorem secure {x y : ℝ} (d : ℕ) (hx : 0≤x) (h : ThresholdBLSCoins.survival (d+1)^d*x≤y) : x≤2*y := by
  have bound := mul_le_mul_of_nonneg_right (half d) hx
  linarith

theorem grouped : ∃ C e : ℕ,∀ (i : ThresholdBLSChoiceKernel.Inputs) (A : Adversary) (x : W)
    {M : Type} [Fintype M] [DecidableEq M] (code : M ↪ W) (Q : ℕ),
    let j : ThresholdBLSGroupedClosed.Inputs := ⟨i,A,x,i.cols+1⟩
    (ThresholdBLSGroupedClosed.reduced j).cost≤C*(ThresholdBLSGroupedClosed.size j+1)^e ∧
    prob (ThresholdBLSGroupedSource.experiment i.P code i.counts i.mat A (ThresholdBLSGroupedTrial.limits i) i.rows x Q)
      (BLSMarking.eligible Q) ≤ 2*prob (BLSForgery.experiment i.P code Q (ThresholdBLSGroupedClosed.reduced j)) (BLSMarking.eligible Q) := by
  obtain ⟨c,e,h⟩ := ThresholdBLSGroupedClosed.endpoint
  refine ⟨c,e,fun i A x _ _ _ code Q => ?_⟩
  obtain ⟨cost,law⟩ := h ⟨i,A,x,i.cols+1⟩ code Q
  exact ⟨cost,secure i.cols ENNReal.toReal_nonneg law⟩

theorem shamir : ∃ C e : ℕ,∀ (P : Certified.Params) (cap : Limits) (A : Adversary) (x : W)
    {M : Type} [Fintype M] [DecidableEq M] (code : M ↪ W) (Q : ℕ),
    let j : ThresholdBLSShamirClosed.Inputs := ⟨P,cap,A,x,cap.dimension+1⟩
    (ThresholdBLSShamirClosed.reduced j).cost≤C*(ThresholdBLSShamirClosed.size j+1)^e ∧
    prob (ThresholdBLSShamirSource.experiment P code A cap x Q) (BLSMarking.eligible Q) ≤
      2*prob (BLSForgery.experiment P code Q (ThresholdBLSShamirClosed.reduced j)) (BLSMarking.eligible Q) := by
  obtain ⟨c,e,h⟩ := ThresholdBLSShamirClosed.endpoint
  refine ⟨c,e,fun P cap A x _ _ _ code Q => ?_⟩
  obtain ⟨cost,law⟩ := h ⟨P,cap,A,x,cap.dimension+1⟩ code Q
  exact ⟨cost,secure cap.dimension ENNReal.toReal_nonneg law⟩
end Foundations.ThresholdBLSUniformLoss
