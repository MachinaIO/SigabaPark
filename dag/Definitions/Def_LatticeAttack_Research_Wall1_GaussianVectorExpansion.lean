import Definitions.Def_LatticeAttack_Research_Wall1_GaussianResidueExpansion
import Definitions.Def_LatticeAttack_Research_Wall1_HigherGaussianComparison
import Mathlib.Analysis.Normed.Ring.InfiniteSum

set_option autoImplicit true

/-! Arbitrary-dimensional weighted residue expansion of an integer Gaussian product. -/
noncomputable section
namespace SigabaNeo.Wall1.GaussianVectorExpansion
open Finset PeriodizedGaussianRelation
open scoped Classical
variable {q : ℕ} [NeZero q]

def gaussianProduct (β : ℝ) {h : ℕ} (v : Fin h → ℤ) : ℝ :=
  ∏ i, Real.exp (-β*(v i : ℝ)^2)

lemma gaussianProduct_nonneg (β : ℝ) {h : ℕ} (v : Fin h → ℤ) :
    0 ≤ gaussianProduct β v := prod_nonneg (fun _ _ ↦ (Real.exp_pos _).le)

lemma gaussianProduct_snoc (β : ℝ) {h : ℕ} (v : Fin h → ℤ) (z : ℤ) :
    gaussianProduct β (Fin.snoc v z) = Real.exp (-β*(z : ℝ)^2)*gaussianProduct β v := by
  simp [gaussianProduct, Fin.prod_univ_castSucc, mul_comm]

lemma gaussianProduct_summable {β : ℝ} (hβ : 0 < β) (h : ℕ) :
    Summable (gaussianProduct β : (Fin h → ℤ) → ℝ) := by
  induction h with
  | zero => exact (hasSum_fintype _).summable
  | succ h ih =>
    let e := Fin.snocEquiv (fun _ : Fin (h+1) ↦ ℤ)
    apply e.summable_iff.mp
    change Summable (fun p : ℤ × (Fin h → ℤ) ↦ gaussianProduct β (Fin.snoc p.2 p.1))
    have H := (summable_int_gauss hβ).mul_of_nonneg ih
      (fun _ ↦ (Real.exp_pos _).le) (gaussianProduct_nonneg β)
    simpa only [Function.comp_apply, e, Fin.snocEquiv_apply, gaussianProduct_snoc] using H

lemma weighted_vector_summable {β : ℝ} (hβ : 0 < β) {h : ℕ}
    (H : (Fin h → ZMod q) → ℝ) :
    Summable (fun v : Fin h → ℤ ↦ gaussianProduct β v * H (fun i ↦ (v i : ZMod q))) := by
  let C := ∑ r, |H r|
  apply Summable.of_norm_bounded ((gaussianProduct_summable hβ h).mul_right C)
  intro v
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (gaussianProduct_nonneg β v)]
  apply mul_le_mul_of_nonneg_left _ (gaussianProduct_nonneg β v)
  exact single_le_sum (fun r _ ↦ abs_nonneg (H r)) (mem_univ _)

/-- A signed test function may depend on every residue coordinate jointly. -/
theorem weighted_vector_sum_eq {β : ℝ} (hβ : 0 < β) (h : ℕ)
    (H : (Fin h → ZMod q) → ℝ) :
    (∑ r : Fin h → ZMod q, (∏ i, weight β (r i)) * H r) =
      ∑' v : Fin h → ℤ, gaussianProduct β v * H (fun i ↦ (v i : ZMod q)) := by
  induction h with
  | zero =>
    simp [gaussianProduct]
    congr 1
    funext i
    exact Fin.elim0 i
  | succ h ih =>
    let eR := Fin.snocEquiv (fun _ : Fin (h+1) ↦ ZMod q)
    let eZ := Fin.snocEquiv (fun _ : Fin (h+1) ↦ ℤ)
    let F (v : Fin (h+1) → ℤ) := gaussianProduct β v * H (fun i ↦ (v i : ZMod q))
    have hF : Summable F := weighted_vector_summable hβ H
    have hsplit (z : ℤ) (v : Fin h → ℤ) :
        F (eZ (z,v)) = Real.exp (-β*(z : ℝ)^2) *
          (gaussianProduct β v * H (Fin.snoc (fun i ↦ (v i : ZMod q)) (z : ZMod q))) := by
      have hv : (fun i : Fin (h+1) ↦ ((show Fin (h+1) → ℤ from Fin.snoc v z) i : ZMod q)) =
          (show Fin (h+1) → ZMod q from Fin.snoc (fun i ↦ (v i : ZMod q)) (z : ZMod q)) := by
        funext i
        refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp
      simp only [F, eZ, Fin.snocEquiv_apply, gaussianProduct_snoc, hv, mul_assoc]
    rw [← Equiv.sum_comp eR, Fintype.sum_prod_type]
    simp only [eR, Fin.snocEquiv_apply, Fin.prod_univ_castSucc, Fin.snoc_castSucc,
      Fin.snoc_last]
    have reorder (v : Fin h → ZMod q) (r : ZMod q) :
        (∏ i, weight β (v i)) * weight β r * H (Fin.snoc v r) =
          weight β r * ((∏ i, weight β (v i)) * H (Fin.snoc v r)) := by ring
    simp_rw [reorder]
    simp only [← mul_sum]
    rw [GaussianResidueExpansion.weighted_sum_eq hβ]
    change _ = ∑' v, F v
    rw [← eZ.tsum_eq F]
    have htotal : Summable (fun c : ℤ × (Fin h → ℤ) ↦ F (eZ c)) := eZ.summable_iff.mpr hF
    rw [htotal.tsum_prod' (fun z ↦ htotal.prod_factor z)]
    apply tsum_congr
    intro z
    simp_rw [hsplit, tsum_mul_left]
    congr 1
    exact ih (fun v ↦ H (Fin.snoc v (z : ZMod q)))

end SigabaNeo.Wall1.GaussianVectorExpansion
#print axioms SigabaNeo.Wall1.GaussianVectorExpansion.weighted_vector_sum_eq
