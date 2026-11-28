import Definitions.Def_LatticeAttack_Research_Wall1_FiniteSixRelationBound
import Definitions.Def_LatticeAttack_Research_Wall1_RawCompatibleChernoff

set_option autoImplicit true

/-! Six-variable relation counting for actual raw candidate tuples. -/
set_option maxRecDepth 4096
noncomputable section
namespace SigabaNeo.Wall1.RawPrefixOccupancy
open Finset ControlledPlane CenteredPrefixOccupancy OrderedFiberTuples
open FiniteSixRelationBound SixGaussianRelationTheta
open scoped Classical
local instance : Fact (Nat.Prime 3329) := ⟨by norm_num⟩

/-- Coordinate encoding works uniformly for every tuple size. -/
def rawTupleCoordinates {k h : ℕ} {T : Finset (Candidate k)}
    (e : orderedTuples T h) : Fin (400+k) → Fin h → ℤ :=
  fun i j ↦ rawFullVector (e j).val i

lemma rawTupleCoordinates_injective {k h : ℕ} {T : Finset (Candidate k)} :
    Function.Injective (rawTupleCoordinates (T := T) (h := h)) := by
  intro e f he
  apply Function.Embedding.ext
  intro j
  apply Subtype.ext
  apply (Fin.appendEquiv (α := ℤ) 400 k).injective
  funext i
  exact congrFun (congrFun he i) j

/-- Every nonzero six-variable relation obeys the same candidate-family Chernoff bound. -/
theorem raw_sextuple_fixed_parameter_bound {k : ℕ} (R β : ℝ) (hβ : 0 < β)
    (S : Finset (orderedTuples (centeredBall k R) 6)) (a : Fin 6 → ZMod 3329)
    (ha : ∀ j, a j ≠ 0)
    (hrel : ∀ e ∈ S, ∀ i, satisfies a 0 (rawTupleCoordinates e i)) :
    (S.card : ℝ) ≤ Real.exp (6*β*R^2) * (thetaProduct 3329 β)^(400+k) := by
  let U := S.image rawTupleCoordinates
  have hcU : U.card = S.card := card_image_of_injective _ rawTupleCoordinates_injective
  have h := card_le_theta_power (400+k) U (6*R^2) β hβ a 0 ha
  have hr : ∀ x ∈ U, ∀ i, satisfies a 0 (x i) := by
    intro x hx i
    obtain ⟨e, he, rfl⟩ := mem_image.mp hx
    exact hrel e he i
  have hE : ∀ x ∈ U, (∑ i, energy (x i)) ≤ 6*R^2 := by
    intro x hx
    obtain ⟨e, _, rfl⟩ := mem_image.mp hx
    dsimp only [energy, rawTupleCoordinates]
    rw [sum_comm]
    calc
      _ ≤ ∑ _j : Fin 6, R^2 :=
        sum_le_sum (fun j _ ↦ (rawFullVector_centered_energy _ (e j).property).2)
      _ = _ := by simp
  have hh := h hr hE
  rw [hcU] at hh
  simpa only [show β*(6*R^2) = 6*β*R^2 by ring] using hh

end SigabaNeo.Wall1.RawPrefixOccupancy
#print axioms SigabaNeo.Wall1.RawPrefixOccupancy.raw_sextuple_fixed_parameter_bound
