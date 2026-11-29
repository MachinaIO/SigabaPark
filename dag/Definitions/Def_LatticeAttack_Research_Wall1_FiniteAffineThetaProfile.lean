module

public import Definitions.Def_LatticeAttack_Research_Wall1_ExplicitThetaProfile
import all Definitions.Def_LatticeAttack_Research_Wall1_ThetaProfile

set_option autoImplicit true

public noncomputable section
namespace SigabaNeo.Wall1
open Finset
/-- A finite injective part of any translate of an integer span has a uniform
explicit theta-profile bound, independent of the translate. -/
theorem finite_affineThetaProfile {α E : Type*} [Fintype α]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {s : ℝ} (hs : 0 < s) {n : ℕ} (b w : Fin n → E)
    (pos : ∀ i, 0 < ‖w i‖)
    (diag : ∀ i, inner ℝ (w i) (b i) = ‖w i‖^2)
    (orth : ∀ i j, i < j → inner ℝ (w j) (b i) = 0)
    (v : E) (e : α → (Fin n → ℤ)) (he : Function.Injective e) :
    (∑ a, Real.exp (-s * ‖v + ∑ i, (e a i : ℝ) • b i‖^2)) ≤
      ∏ i, thetaFactor (s * ‖w i‖^2) := by
  classical
  let f (c : Fin n → ℤ) := Real.exp (-s * ‖v + ∑ i, (c i : ℝ) • b i‖^2)
  have h := affineThetaProfile hs b w pos diag orth v
  have hsum : (∑ a, f (e a)) = ∑ c ∈ univ.image e, f c := by
    rw [sum_image]
    exact fun a _ b _ hab ↦ he hab
  change (∑ a, f (e a)) ≤ _
  rw [hsum]
  exact (h.1.sum_le_tsum _ (fun _ _ ↦ (Real.exp_pos _).le)).trans h.2

end SigabaNeo.Wall1
#print axioms SigabaNeo.Wall1.finite_affineThetaProfile
