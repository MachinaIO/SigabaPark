import Definitions.Def_Foundations_ThresholdBLSShamirDirection

/-! The Shamir masking slope is a product of public row factors selected by the coalition. -/
namespace Foundations.ThresholdBLSShamirProduct
open Pairing ThresholdBLSLinear ThresholdBLSEmbedding Polynomial
open Cslib.Crypto.Protocols.SecretSharing
variable (P : Certified.Params) {N : ℕ} (p : Shamir.Params (F P) (Fin N))
variable (J : Finset (Fin N))

noncomputable def poly : Polynomial (F P) := ∏ j∈J,(1-C (p.point j)⁻¹*X)
def factor (i j : Fin N) := 1-(p.point j)⁻¹*p.point i

theorem eval (x : F P) : (poly P p J).eval x=∏ j∈J,(1-(p.point j)⁻¹*x) := by
  simp [poly,Polynomial.eval_prod]

theorem constant : (poly P p J).coeff 0=1 := by
  rw [Polynomial.coeff_zero_eq_eval_zero,eval]
  simp

theorem degree (h : ¬Shamir.authorized p J) : (poly P p J).divX.degree<p.threshold := by
  have card : J.card≤p.threshold := by unfold Shamir.authorized at h;omega
  have le (j : Fin N) : (1-C (p.point j)⁻¹*X : Polynomial (F P)).natDegree≤1 :=
    (natDegree_sub_le ..).trans (max_le (by simp) ((natDegree_C_mul_le ..).trans (by simp)))
  have b : (poly P p J).natDegree≤p.threshold := by
    apply (natDegree_prod_le _ _).trans
    exact (Finset.sum_le_sum fun j _ => le j).trans (by simpa using card)
  have nz : poly P p J≠0 := by
    intro hz
    have z := constant P p J
    simp [hz] at z
  exact (degree_divX_lt nz).trans_le (degree_le_of_natDegree_le b)

noncomputable def direction (h : ¬Shamir.authorized p J) :=
  degreeLTEquiv (F P) p.threshold ⟨(poly P p J).divX,mem_degreeLT.2 (degree P p J h)⟩

theorem slope_product (h : ¬Shamir.authorized p J) (i : Fin N) :
    slope P (ThresholdBLSShamir.matrix P p) (direction P p J h) i=∏ j∈J,factor P p i j := by
  have e := congrArg (Polynomial.eval (p.point i)) (X_mul_divX_add (poly P p J))
  simp only [eval_add,eval_mul,eval_X,eval_C,constant,eval] at e
  unfold ThresholdBLSEmbedding.slope
  rw [ThresholdBLSShamir.row,Shamir.share,Shamir.Polynomial.sharingPolynomial_eval]
  simpa [direction,Shamir.Polynomial.tailPolynomial,factor,add_comm] using e

theorem hidden (h : ¬Shamir.authorized p J) (i : Fin N) (mem : i∈J) :
    slope P (ThresholdBLSShamir.matrix P p) (direction P p J h) i=0 := by
  rw [slope_product]
  exact Finset.prod_eq_zero mem (by simp [factor,p.point_nonzero])

end Foundations.ThresholdBLSShamirProduct
