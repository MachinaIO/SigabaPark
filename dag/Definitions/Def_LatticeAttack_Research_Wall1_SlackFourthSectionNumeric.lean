import Definitions.Def_LatticeAttack_Research_Wall1_ThetaElementaryBounds
import Definitions.Def_LatticeAttack_Research_Wall1_FiniteFourRelationBound
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds

set_option autoImplicit true

/-! Explicit rational bounds for the fourth-order theta section. -/
noncomputable section
namespace SigabaNeo.Wall1.SlackFourthSectionNumeric

def beta : ℝ := 1557 / (8*8415829)
lemma beta_pos : 0 < beta := by norm_num [beta]

lemma theta_le_close_to_one {a : ℝ} (ha : 12 ≤ a) :
    thetaFactor a ≤ (1001:ℝ)/1000 := by
  have h12 : (4096:ℝ) ≤ Real.exp 12 := by
    have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) Real.exp_one_gt_two.le 12
    norm_num only [← Real.exp_nat_mul, Nat.cast_ofNat, mul_one] at h
    exact h
  have hx : Real.exp (-a) ≤ (1:ℝ)/4096 := by
    rw [Real.exp_neg]
    simpa only [one_div] using one_div_le_one_div_of_le (by norm_num : (0:ℝ)<4096)
      (h12.trans (Real.exp_le_exp.mpr ha))
  have hx3 : Real.exp (-3*a) ≤ (1:ℝ)/4096 :=
    (Real.exp_le_exp.mpr (by linarith : -3*a ≤ -a)).trans hx
  have hd : 0 < 1-Real.exp (-3*a) := by linarith
  have ht : 2*Real.exp (-a)/(1-Real.exp (-3*a)) ≤ (1:ℝ)/1000 := by
    apply (div_le_iff₀ hd).mpr
    linarith
  have h := thetaFactor_le_geometric (by linarith : 0 < a)
  linarith

/-- Conservative section bound with room for the final rational certificate. -/
theorem thetaProduct_le : FiniteFourRelationBound.thetaProduct 3329 beta ≤ 25500000 := by
  have hp : Real.pi ≤ (22:ℝ)/7 := by linarith [Real.pi_lt_d20]
  have hb := beta_pos
  have hA : Real.sqrt (Real.pi/(2*beta)) ≤ 261 := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by norm_num, ?_⟩
    apply (div_le_iff₀ (by positivity : 0 < 2*beta)).mpr
    norm_num [beta]
    linarith
  have hB : Real.sqrt (Real.pi/(3*beta/2)) ≤ 301 := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by norm_num, ?_⟩
    apply (div_le_iff₀ (by positivity : 0 < 3*beta/2)).mpr
    norm_num [beta]
    linarith
  have hC : Real.sqrt (Real.pi/(4*beta/3)) ≤ 320 := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by norm_num, ?_⟩
    apply (div_le_iff₀ (by positivity : 0 < 4*beta/3)).mpr
    norm_num [beta]
    linarith
  have h0 (a : ℝ) : 0 ≤ thetaFactor a := tsum_nonneg (fun _ ↦ (Real.exp_pos _).le)
  have hta : thetaFactor (2*beta) ≤ 262 :=
    (thetaFactor_le_one_add_sqrt (by positivity)).trans (by linarith)
  have htb : thetaFactor (3*beta/2) ≤ 302 :=
    (thetaFactor_le_one_add_sqrt (by positivity)).trans (by linarith)
  have htc : thetaFactor (4*beta/3) ≤ 321 :=
    (thetaFactor_le_one_add_sqrt (by positivity)).trans (by linarith)
  have htd : thetaFactor (beta*(3329:ℝ)^2/4) ≤ (1001:ℝ)/1000 :=
    theta_le_close_to_one (by norm_num [beta])
  unfold FiniteFourRelationBound.thetaProduct
  calc
    _ ≤ 262*302*321*((1001:ℝ)/1000) := by
      gcongr <;> first | exact h0 _ | simpa using htd
    _ ≤ _ := by norm_num

end SigabaNeo.Wall1.SlackFourthSectionNumeric
#print axioms SigabaNeo.Wall1.SlackFourthSectionNumeric.thetaProduct_le
