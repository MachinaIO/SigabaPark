import Definitions.Def_LatticeAttack_Research_Wall1_DualGramLower
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

set_option autoImplicit true

/-! Separation from the real span of three integer dual vectors. -/
noncomputable section
namespace SigabaNeo.Wall1.DualMinorDivisibility
open Finset Matrix Submodule
open scoped RealInnerProductSpace

/-- The orthogonal residual is a row combination with coefficient one on row zero. -/
theorem projection_residual_coefficients (x : Fin 4 → EuclideanSpace ℝ (Fin 7)) :
    ∃ c : Fin 4 → ℝ, c 0 = 1 ∧
      (∑ l, c l • x l) = x 0 -
        (span ℝ (Set.range (fun j : Fin 3 ↦ x j.succ))).starProjection (x 0) := by
  let S := span ℝ (Set.range (fun j : Fin 3 ↦ x j.succ))
  obtain ⟨b,hb⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp
    (S.starProjection_apply_mem (x 0))
  refine ⟨Fin.cons 1 (fun j ↦ -b j), rfl, ?_⟩
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, one_smul, neg_smul, sum_neg_distrib]
  rw [hb]
  rfl

/-- The distance to the three-row span has squared size at least q^2 divided by
its Gram determinant. Orthogonal projection and its coefficients are constructed. -/
theorem dual_projection_separation
    (p : SlackMomentCertificate.CoefficientEncoding 7 4)
    (hp : p ∈ SlackMomentCertificate.admissibleEncodings 7 4)
    (W : Matrix (Fin 4) (Fin 7) ℤ)
    (hW : ∀ i j, ∑ k, (W i k : ZMod 3329) * p.2 k j = 0)
    (hr : (W.map (fun x ↦ (x : ℝ))).rank = 4) :
    let x : Fin 4 → EuclideanSpace ℝ (Fin 7) :=
      fun l ↦ WithLp.toLp 2 (fun k ↦ (W l k : ℝ))
    let S := span ℝ (Set.range (fun j : Fin 3 ↦ x j.succ))
    let D := (Matrix.gram ℝ (fun j : Fin 3 ↦ x j.succ)).det
    0 < D ∧ (3329 : ℝ)^2 / D ≤ ‖x 0 - S.starProjection (x 0)‖^2 := by
  dsimp only
  let x : Fin 4 → EuclideanSpace ℝ (Fin 7) :=
    fun l ↦ WithLp.toLp 2 (fun k ↦ (W l k : ℝ))
  let S := span ℝ (Set.range (fun j : Fin 3 ↦ x j.succ))
  let D := (Matrix.gram ℝ (fun j : Fin 3 ↦ x j.succ)).det
  obtain ⟨c,hc,heq⟩ := projection_residual_coefficients x
  have ho : ∀ j : Fin 3, ⟪∑ l, c l • x l, x j.succ⟫ = 0 := by
    intro j
    rw [heq]
    exact S.starProjection_inner_eq_zero _ _ (subset_span ⟨j,rfl⟩)
  have hlo := dual_orthogonal_residual_gram_lower p hp W hW hr c hc ho
  change (3329 : ℝ)^2 ≤ ‖∑ l, c l • x l‖^2 * D at hlo
  rw [heq] at hlo
  have hD : 0 < D := by
    by_contra hn
    have hn' : D ≤ 0 := le_of_not_gt hn
    have := mul_nonpos_of_nonneg_of_nonpos
      (sq_nonneg ‖x 0 - S.starProjection (x 0)‖) hn'
    norm_num at hlo ⊢
    nlinarith
  exact ⟨hD, (div_le_iff₀ hD).mpr hlo⟩

/-- Three independent rows and a fourth outside their span have full real rank. -/
theorem real_row_rank_of_outside_span (M : Matrix (Fin 4) (Fin 7) ℝ)
    (hi : LinearIndependent ℝ (fun j : Fin 3 ↦
      (WithLp.toLp 2 (M j.succ) : EuclideanSpace ℝ (Fin 7))))
    (hn : (WithLp.toLp 2 (M 0) : EuclideanSpace ℝ (Fin 7)) ∉
      span ℝ (Set.range (fun j : Fin 3 ↦
        (WithLp.toLp 2 (M j.succ) : EuclideanSpace ℝ (Fin 7))))) : M.rank = 4 := by
  let x : Fin 4 → EuclideanSpace ℝ (Fin 7) := fun i ↦ WithLp.toLp 2 (M i)
  have hx : LinearIndependent ℝ x := by
    have h := linearIndependent_finCons.mpr ⟨hi,hn⟩
    change LinearIndependent ℝ (Fin.cons (x 0) (Fin.tail x)) at h
    simpa only [Fin.cons_self_tail] using h
  have hraw := hx.map' (WithLp.linearEquiv 2 ℝ (Fin 7 → ℝ)).toLinearMap
    (LinearMap.ker_eq_bot.mpr (WithLp.linearEquiv 2 ℝ (Fin 7 → ℝ)).injective)
  exact hraw.rank_matrix

/-- An independent three-vector dual family gives a uniform separation for every
dual vector outside its real span. -/
theorem dual_projection_separation_of_outside
    (p : SlackMomentCertificate.CoefficientEncoding 7 4)
    (hp : p ∈ SlackMomentCertificate.admissibleEncodings 7 4)
    (b : Fin 3 → Fin 7 → ℤ) (w : Fin 7 → ℤ)
    (hb : ∀ i j, ∑ k, (b i k : ZMod 3329) * p.2 k j = 0)
    (hw : ∀ j, ∑ k, (w k : ZMod 3329) * p.2 k j = 0)
    (hi : LinearIndependent ℝ (fun j ↦
      (WithLp.toLp 2 (fun k ↦ (b j k : ℝ)) : EuclideanSpace ℝ (Fin 7))))
    (hn : (WithLp.toLp 2 (fun k ↦ (w k : ℝ)) : EuclideanSpace ℝ (Fin 7)) ∉
      span ℝ (Set.range (fun j ↦
        (WithLp.toLp 2 (fun k ↦ (b j k : ℝ)) : EuclideanSpace ℝ (Fin 7))))) :
    let v : Fin 3 → EuclideanSpace ℝ (Fin 7) := fun j ↦ WithLp.toLp 2 (fun k ↦ (b j k : ℝ))
    let z : EuclideanSpace ℝ (Fin 7) := WithLp.toLp 2 (fun k ↦ (w k : ℝ))
    let S := span ℝ (Set.range v)
    0 < (Matrix.gram ℝ v).det ∧
      (3329 : ℝ)^2 / (Matrix.gram ℝ v).det ≤ ‖z - S.starProjection z‖^2 := by
  let W : Matrix (Fin 4) (Fin 7) ℤ := Fin.cons w b
  have hW : ∀ i j, ∑ k, (W i k : ZMod 3329) * p.2 k j = 0 := by
    intro i j
    refine Fin.cases ?_ (fun l ↦ ?_) i
    · exact hw j
    · exact hb l j
  have hr : (W.map (fun x ↦ (x : ℝ))).rank = 4 :=
    real_row_rank_of_outside_span _ hi hn
  exact dual_projection_separation p hp W hW hr

end SigabaNeo.Wall1.DualMinorDivisibility
#print axioms SigabaNeo.Wall1.DualMinorDivisibility.dual_projection_separation

#print axioms SigabaNeo.Wall1.DualMinorDivisibility.dual_projection_separation_of_outside
