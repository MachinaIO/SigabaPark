import Definitions.Def_LatticeAttack_Research_Wall1_FiniteFourRelationBound
import Definitions.Def_LatticeAttack_Research_Wall1_RawCompatibleChernoff

set_option autoImplicit true

/-! Fixed-coefficient Gaussian counting for actual raw candidate quadruples. -/
set_option maxRecDepth 4096
noncomputable section
namespace SigabaNeo.Wall1.RawPrefixOccupancy
open Finset ControlledPlane CenteredPrefixOccupancy OrderedFiberTuples
open FiniteFourRelationBound GaussianRelationTheta
open scoped Classical
local instance : Fact (Nat.Prime 3329) := ⟨by norm_num⟩

/-- Coordinatewise encoding of four full raw vectors. -/
def rawQuadrupleCoordinates {k : ℕ} {T : Finset (Candidate k)}
    (e : orderedTuples T 4) : Fin (400+k) → Tuple := fun i ↦
  (rawFullVector (e 0).val i, rawFullVector (e 1).val i,
    rawFullVector (e 2).val i, rawFullVector (e 3).val i)

lemma rawQuadrupleCoordinates_injective {k : ℕ} {T : Finset (Candidate k)} :
    Function.Injective (rawQuadrupleCoordinates (T := T)) := by
  intro e f h
  apply Function.Embedding.ext
  intro j
  apply Subtype.ext
  apply (Fin.appendEquiv (α := ℤ) 400 k).injective
  funext i
  have hi := congrFun h i
  fin_cases j
  · exact congrArg Prod.fst hi
  · exact congrArg (fun t : Tuple ↦ t.2.1) hi
  · exact congrArg (fun t : Tuple ↦ t.2.2.1) hi
  · exact congrArg (fun t : Tuple ↦ t.2.2.2) hi

/-- A single nonzero coefficient relation bounds the actual ordered quadruple subfamily. -/
theorem raw_quadruple_fixed_parameter_bound {k : ℕ} (R β : ℝ) (hβ : 0 < β)
    (S : Finset (orderedTuples (centeredBall k R) 4)) (a b c d : ZMod 3329)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0)
    (hrel : ∀ e ∈ S, ∀ i, satisfies a b c d (rawQuadrupleCoordinates e i)) :
    (S.card : ℝ) ≤ Real.exp (4*β*R^2) * (thetaProduct 3329 β)^(400+k) := by
  let U := S.image rawQuadrupleCoordinates
  have hcU : U.card = S.card := card_image_of_injective _ rawQuadrupleCoordinates_injective
  have h := card_le_theta_power (400+k) U (4*R^2) β hβ a b c d ha hb hc hd
  have hr : ∀ x ∈ U, ∀ i, satisfies a b c d (x i) := by
    intro x hx i
    obtain ⟨e, he, rfl⟩ := mem_image.mp hx
    exact hrel e he i
  have hE : ∀ x ∈ U, (∑ i, energy (x i)) ≤ 4*R^2 := by
    intro x hx
    obtain ⟨e, _, rfl⟩ := mem_image.mp hx
    have h0 := (rawFullVector_centered_energy _ (e 0).property).2
    have h1 := (rawFullVector_centered_energy _ (e 1).property).2
    have h2 := (rawFullVector_centered_energy _ (e 2).property).2
    have h3 := (rawFullVector_centered_energy _ (e 3).property).2
    simp only [rawQuadrupleCoordinates, energy, sum_add_distrib]
    linarith
  have hh := h hr hE
  rw [hcU] at hh
  simpa only [show β*(4*R^2) = 4*β*R^2 by ring] using hh

end SigabaNeo.Wall1.RawPrefixOccupancy
#print axioms SigabaNeo.Wall1.RawPrefixOccupancy.raw_quadruple_fixed_parameter_bound
