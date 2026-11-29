import Definitions.Def_LatticeAttack_Research_Wall1_CoefficientCongruenceLattice
import Definitions.Def_LatticeAttack_Research_Wall1_SixGaussianRelationTheta

set_option autoImplicit true

/-! The finite coefficient partition is bounded by its convergent full lattice theta series. -/
noncomputable section
namespace SigabaNeo.Wall1.CoefficientCongruenceLattice
open Finset GaussianVectorExpansion
open scoped Classical

/-- Full Gaussian weight in the unique integer coordinates of the coefficient lattice. -/
def encodedGaussian {h r : ℕ} (a : Fin r ↪ Fin h) (L : Fin h → Fin r → ℤ)
    (β : ℝ) (z : Coordinates a) : ℝ :=
  Real.exp (-β * ∑ i, (encode a L z i : ℝ)^2)

/-- Injectivity into the ambient integer grid proves convergence without any profile assumptions. -/
theorem encodedGaussian_summable {h r : ℕ} (a : Fin r ↪ Fin h)
    (L : Fin h → Fin r → ℤ) (hL : ∀ i j, L (a i) j = if i = j then 1 else 0)
    {β : ℝ} (hβ : 0 < β) : Summable (encodedGaussian a L β) := by
  have hg : Summable (fun v : Fin h → ℤ ↦ Real.exp (-β * ∑ i, (v i : ℝ)^2)) := by
    apply (gaussianProduct_summable hβ h).congr
    intro v
    exact gaussianProduct_eq_exp β v
  exact hg.comp_injective (encode_injective a L hL)

/-- The exact centered finite partition is at most the full primal lattice theta series. -/
theorem partition_le_encoded_theta {h r : ℕ} (a : Fin r ↪ Fin h)
    (c : Fin h → Fin r → ZMod 3329) (hc : ∀ j, c (a j) = Pi.single j 1)
    {β : ℝ} (hβ : 0 < β) :
    AffineCoefficientPartition.partition a c β ≤ ∑' z, encodedGaussian a (lift c) β z := by
  obtain ⟨f,hf⟩ := scalar_coordinate_embedding a c hc
  have hs := encodedGaussian_summable a (lift c) (lift_basis a c hc) hβ
  have he (v : {v : AffineCoefficientPartition.Scalar h //
      AffineCoefficientPartition.satisfies a c v}) :
      encodedGaussian a (lift c) β (f v) =
        Real.exp (-β * AffineCoefficientPartition.energy v.val) := by
    unfold encodedGaussian
    rw [hf v]
    rfl
  have hsum := hs.sum_le_tsum (univ.image f) (fun _ _ ↦ (Real.exp_pos _).le)
  rw [sum_image (fun _ _ _ _ h ↦ f.injective h)] at hsum
  change (∑ v, encodedGaussian a (lift c) β (f v)) ≤
    ∑' z, encodedGaussian a (lift c) β z at hsum
  simpa only [he, AffineCoefficientPartition.partition] using hsum

end SigabaNeo.Wall1.CoefficientCongruenceLattice
#print axioms SigabaNeo.Wall1.CoefficientCongruenceLattice.encodedGaussian_summable
#print axioms SigabaNeo.Wall1.CoefficientCongruenceLattice.partition_le_encoded_theta
