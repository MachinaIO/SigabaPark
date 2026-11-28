import Definitions.Def_LatticeAttack_Research_Wall1_ExplicitThetaProfile
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic

set_option autoImplicit true

/-! Exact theta profile for the lattice x+y+z+w = 0 modulo q. -/
noncomputable section
namespace SigabaNeo.Wall1.FourRelationTheta
open InnerProductSpace
abbrev Space := EuclideanSpace ℝ (Fin 4)
def vec (x y z w : ℝ) : Space := WithLp.toLp 2 ![x,y,z,w]
def generators (q : ℝ) : Fin 4 → Space :=
  ![vec 1 0 0 (-1), vec 0 1 0 (-1), vec 0 0 1 (-1), vec 0 0 0 q]
def witnesses (q : ℝ) : Fin 4 → Space :=
  ![vec 1 0 0 (-1), vec (-(1/2)) 1 0 (-(1/2)),
    vec (-(1/3)) (-(1/3)) 1 (-(1/3)), vec (q/4) (q/4) (q/4) (q/4)]
def squaredLengths (q : ℝ) : Fin 4 → ℝ := ![2,3/2,4/3,q^2/4]

lemma norm_sq (q : ℝ) (i : Fin 4) :
    ‖witnesses q i‖^2 = squaredLengths q i := by
  fin_cases i <;>
    simp [witnesses, squaredLengths, EuclideanSpace.real_norm_sq_eq, vec,
      Fin.sum_univ_succ] <;> ring

lemma diagonal (q : ℝ) (i : Fin 4) :
    ⟪witnesses q i, generators q i⟫_ℝ = ‖witnesses q i‖^2 := by
  rw [norm_sq]
  fin_cases i <;>
    simp [witnesses, generators, squaredLengths, vec, PiLp.inner_apply, EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_succ] <;> ring

lemma orthogonal (q : ℝ) (i j : Fin 4) (hij : i < j) :
    ⟪witnesses q j, generators q i⟫_ℝ = 0 := by
  fin_cases i <;> fin_cases j <;> norm_num at hij
  all_goals simp [witnesses, generators, vec, PiLp.inner_apply, Fin.sum_univ_succ] <;> ring

lemma norm_pos {q : ℝ} (hq : 0 < q) (i : Fin 4) : 0 < ‖witnesses q i‖ := by
  have hs : 0 < ‖witnesses q i‖^2 := by
    rw [norm_sq]
    fin_cases i <;> simp [squaredLengths] <;> positivity
  nlinarith [norm_nonneg (witnesses q i)]

/-- The full integer span, rather than a continuous approximation, obeys this theta bound. -/
theorem theta_bound {q β : ℝ} (hq : 0 < q) (hβ : 0 < β) :
    Summable (fun c : Fin 4 → ℤ ↦ Real.exp (-β * ‖∑ i, (c i : ℝ) • generators q i‖^2)) ∧
    (∑' c : Fin 4 → ℤ, Real.exp (-β * ‖∑ i, (c i : ℝ) • generators q i‖^2)) ≤
      thetaFactor (2*β) * thetaFactor (3*β/2) * thetaFactor (4*β/3) *
        thetaFactor (β*q^2/4) := by
  have h := explicitThetaProfile hβ (generators q) (witnesses q)
    (norm_pos hq) (diagonal q) (orthogonal q)
  refine ⟨h.1, ?_⟩
  simpa [norm_sq, squaredLengths, Fin.prod_univ_succ, mul_assoc, mul_comm,
    mul_left_comm, div_eq_mul_inv] using h.2

lemma span_coordinates (q : ℝ) (c : Fin 4 → ℤ) :
    (∑ i, (c i : ℝ) • generators q i) =
      vec (c 0) (c 1) (c 2) (q*(c 3)-c 0-c 1-c 2) := by
  ext i
  fin_cases i <;> simp [generators, vec, Fin.sum_univ_succ] <;> ring

lemma span_norm_sq (q : ℝ) (c : Fin 4 → ℤ) :
    ‖∑ i, (c i : ℝ) • generators q i‖^2 =
      (c 0 : ℝ)^2+(c 1 : ℝ)^2+(c 2 : ℝ)^2+
        (q*(c 3 : ℝ)-c 0-c 1-c 2)^2 := by
  rw [span_coordinates]
  simp [EuclideanSpace.real_norm_sq_eq, vec, Fin.sum_univ_succ]
  ring

/-- Coordinate form of the congruence-lattice estimate, ready for reindexing integer lifts. -/
theorem coordinate_theta_bound {q β : ℝ} (hq : 0 < q) (hβ : 0 < β) :
    (∑' c : Fin 4 → ℤ, Real.exp (-β*((c 0 : ℝ)^2+(c 1 : ℝ)^2+(c 2 : ℝ)^2+
        (q*(c 3 : ℝ)-c 0-c 1-c 2)^2))) ≤
      thetaFactor (2*β) * thetaFactor (3*β/2) * thetaFactor (4*β/3) *
        thetaFactor (β*q^2/4) := by
  simpa only [span_norm_sq] using (theta_bound hq hβ).2

end SigabaNeo.Wall1.FourRelationTheta
#print axioms SigabaNeo.Wall1.FourRelationTheta.theta_bound

#print axioms SigabaNeo.Wall1.FourRelationTheta.coordinate_theta_bound
