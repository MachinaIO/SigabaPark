import Definitions.Def_LatticeAttack_Research_Wall1_FiniteFourierRelation
import Definitions.Def_LatticeAttack_Research_Wall1_GaussianSmoothing1D

set_option autoImplicit true

/-! Periodized integer Gaussian weights for the four-circuit Fourier comparison. -/
noncomputable section
namespace SigabaNeo.Wall1.PeriodizedGaussianRelation
open Finset
variable {q : ℕ} [NeZero q]

/-- All integer lifts of a residue, with their Gaussian weights. -/
def weight (β : ℝ) (r : ZMod q) : ℝ :=
  ∑' z : {z : ℤ // (z : ZMod q) = r}, Real.exp (-β*(z.val : ℝ)^2)

lemma weight_nonneg (β : ℝ) (r : ZMod q) : 0 ≤ weight β r :=
  tsum_nonneg (fun _ ↦ (Real.exp_pos _).le)

lemma fiber_summable {β : ℝ} (hβ : 0 < β) (r : ZMod q) :
    Summable (fun z : {z : ℤ // (z : ZMod q) = r} ↦ Real.exp (-β*(z.val : ℝ)^2)) :=
  (summable_int_gauss hβ).comp_injective Subtype.val_injective

def negFiber (r : ZMod q) :
    {z : ℤ // (z : ZMod q) = r} ≃ {z : ℤ // (z : ZMod q) = -r} where
  toFun z := ⟨-z.val, by simp [z.property]⟩
  invFun z := ⟨-z.val, by simp [z.property]⟩
  left_inv z := by ext; simp
  right_inv z := by ext; simp

lemma weight_even (β : ℝ) (r : ZMod q) : weight β (-r) = weight β r := by
  unfold weight
  rw [← (negFiber r).tsum_eq]
  apply tsum_congr
  intro z
  simp only [negFiber, Equiv.coe_fn_mk, Int.cast_neg, neg_sq]

/-- Every individual integer lift is dominated by its residue's periodized mass. -/
lemma term_le_weight {β : ℝ} (hβ : 0 < β) (z : ℤ) :
    Real.exp (-β*(z : ℝ)^2) ≤ weight β (z : ZMod q) := by
  exact (fiber_summable hβ (z : ZMod q)).le_tsum
    ⟨z, rfl⟩ (fun _ _ ↦ (Real.exp_pos _).le)

/-- The coefficient-uniform comparison now has an actual Gaussian weight,
not an abstract even-function premise. -/
theorem gaussian_relation_le_equal [Fact (Nat.Prime q)] (β : ℝ)
    (a b c d : ZMod q) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) :
    FiniteFourierRelation.realRelation (weight β) a b c d ≤
      FiniteFourierRelation.realRelation (weight (q := q) β) 1 1 1 1 :=
  FiniteFourierRelation.realRelation_le_equal (weight β) (weight_even β)
    (weight_nonneg β) a b c d ha hb hc hd

end SigabaNeo.Wall1.PeriodizedGaussianRelation
#print axioms SigabaNeo.Wall1.PeriodizedGaussianRelation.gaussian_relation_le_equal
#print axioms SigabaNeo.Wall1.PeriodizedGaussianRelation.term_le_weight
