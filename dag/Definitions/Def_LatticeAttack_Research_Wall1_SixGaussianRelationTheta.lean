import Definitions.Def_LatticeAttack_Research_Wall1_GaussianVectorExpansion
import Definitions.Def_LatticeAttack_Research_Wall1_SixRelationLattice

set_option autoImplicit true

/-! Connect arbitrary-arity residue relations and the six-coordinate integer theta bound. -/
noncomputable section
namespace SigabaNeo.Wall1.GaussianVectorExpansion
open Finset PeriodizedGaussianRelation FiniteFourierRelation
open scoped Classical
variable {q h : ℕ} [NeZero q]

lemma gaussianProduct_eq_exp (β : ℝ) (v : Fin h → ℤ) :
    gaussianProduct β v = Real.exp (-β * ∑ i, (v i : ℝ)^2) := by
  rw [gaussianProduct, ← Real.exp_sum, mul_sum]

/-- The complete integer-lift expansion holds in every arity and for every right-hand side. -/
theorem higher_relation_expansion {β : ℝ} (hβ : 0 < β)
    (a : Fin h → ZMod q) (s : ZMod q) :
    realHigherRelation (weight β) a s =
      ∑' v : Fin h → ℤ, if (∑ i, a i*(v i : ZMod q)) = s then
        Real.exp (-β * ∑ i, (v i : ℝ)^2) else 0 := by
  have H := weighted_vector_sum_eq hβ h
    (fun r : Fin h → ZMod q ↦ if (∑ i, a i*r i) = s then (1 : ℝ) else 0)
  simpa only [realHigherRelation, mul_ite, mul_one, mul_zero, gaussianProduct_eq_exp] using H

/-- The equal six-variable relation is exactly the theta sum of all integer congruence solutions. -/
theorem equal_six_relation_eq_lattice {β : ℝ} (hβ : 0 < β) :
    realHigherRelation (weight (q := q) β) (fun _ : Fin 6 ↦ 1) 0 =
      ∑' v : SixRelationLattice.Relation q,
        Real.exp (-β * ∑ i, (v.val i : ℝ)^2) := by
  rw [higher_relation_expansion hβ]
  simp only [one_mul]
  let S : Set (Fin 6 → ℤ) := {v | (∑ i, (v i : ZMod q)) = 0}
  let e : S ≃ SixRelationLattice.Relation q :=
    { toFun := fun v ↦ ⟨v.val, by simpa only [S, Set.mem_setOf_eq] using v.property⟩
      invFun := fun v ↦ ⟨v.val, by simpa only [S, Set.mem_setOf_eq] using v.property⟩
      left_inv := fun v ↦ by rfl
      right_inv := fun v ↦ by rfl }
  calc
    _ = ∑' v : S, Real.exp (-β * ∑ i, (v.val i : ℝ)^2) := by
      simpa only [S, Set.indicator, Set.mem_setOf_eq] using
        (_root_.tsum_subtype S (fun v ↦ Real.exp (-β * ∑ i, (v i : ℝ)^2))).symm
    _ = _ := e.tsum_eq (fun v ↦ Real.exp (-β * ∑ i, (v.val i : ℝ)^2))

end SigabaNeo.Wall1.GaussianVectorExpansion
namespace SigabaNeo.Wall1.SixGaussianRelationTheta
open FiniteFourierRelation PeriodizedGaussianRelation
variable {q : ℕ} [NeZero q] [Fact q.Prime]

def thetaProduct (q : ℕ) (β : ℝ) : ℝ :=
  thetaFactor (2*β) * thetaFactor (3*β/2) * thetaFactor (4*β/3) *
    thetaFactor (5*β/4) * thetaFactor (6*β/5) * thetaFactor (β*(q : ℝ)^2/6)

/-- All six coefficients and all right-hand sides obey the same explicit Gaussian bound. -/
theorem gaussian_relation_le_theta {β : ℝ} (hβ : 0 < β) (a : Fin 6 → ZMod q)
    (ha : ∀ i, a i ≠ 0) (s : ZMod q) :
    realHigherRelation (weight β) a s ≤ thetaProduct q β := by
  apply (gaussian_higher_relation_le_equal (by decide) (by decide) β a ha s).trans
  rw [GaussianVectorExpansion.equal_six_relation_eq_lattice hβ]
  exact SixRelationLattice.relation_theta_bound q hβ

end SigabaNeo.Wall1.SixGaussianRelationTheta
#print axioms SigabaNeo.Wall1.GaussianVectorExpansion.higher_relation_expansion
#print axioms SigabaNeo.Wall1.SixGaussianRelationTheta.gaussian_relation_le_theta
