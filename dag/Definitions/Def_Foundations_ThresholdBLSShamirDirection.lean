import Definitions.Def_Foundations_ThresholdBLSShamir

/-! An explicit interpolation formula for the Shamir reduction direction after coalition selection. -/
namespace Foundations.ThresholdBLSShamirDirection
open SigabaNeo Pairing ThresholdBLSLinear ThresholdBLSEmbedding
open Cslib.Crypto.Protocols.SecretSharing
variable (P : Certified.Params) {N : ℕ} (p : Shamir.Params (F P) (Fin N))
variable (J : Finset (Fin N))

noncomputable def poly := Lagrange.interpolate J.attach (fun j : J => p.point j)
  (fun j : J => -(p.point j)⁻¹)

theorem injective : Set.InjOn (fun j : J => p.point j) (J.attach : Set J) :=
  (p.point_injective.comp Subtype.val_injective).injOn

theorem degree (h : ¬Shamir.authorized p J) : (poly P p J).degree < p.threshold := by
  have card : J.card ≤ p.threshold := by unfold Shamir.authorized at h; omega
  apply lt_of_lt_of_le (Lagrange.degree_interpolate_lt (r := fun j : J => -(p.point j)⁻¹) (injective P p J))
  simpa using card

noncomputable def direction (h : ¬Shamir.authorized p J) :=
  Polynomial.degreeLTEquiv (F P) p.threshold ⟨poly P p J,Polynomial.mem_degreeLT.2 (degree P p J h)⟩

theorem slope_at (h : ¬Shamir.authorized p J) (i : Fin N) :
    slope P (ThresholdBLSShamir.matrix P p) (direction P p J h) i =
      1 + p.point i * (poly P p J).eval (p.point i) := by
  unfold ThresholdBLSEmbedding.slope
  rw [ThresholdBLSShamir.row,Shamir.share,Shamir.Polynomial.sharingPolynomial_eval]
  simp [direction,Shamir.Polynomial.tailPolynomial]

theorem hidden (h : ¬Shamir.authorized p J) (j : J) :
    slope P (ThresholdBLSShamir.matrix P p) (direction P p J h) j=0 := by
  rw [slope_at,poly,Lagrange.eval_interpolate_at_node (r := fun j : J => -(p.point j)⁻¹) (injective P p J) (by simp)]
  simp [p.point_nonzero j]

end Foundations.ThresholdBLSShamirDirection
