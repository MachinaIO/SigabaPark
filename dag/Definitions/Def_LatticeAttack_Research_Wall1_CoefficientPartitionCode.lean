import Definitions.Def_LatticeAttack_Research_Wall1_CoefficientDualThetaBridge
import Definitions.Def_LatticeAttack_Research_Wall1_AffineCoefficientPartition

/-! Original centered scalar partitions bounded by periodized coefficient code masses. -/
set_option autoImplicit false
noncomputable section
namespace SigabaNeo.Wall1.AffineCoefficientPartition
open Finset PeriodizedGaussianRelation RawPrefixOccupancy
open scoped Classical

/-- Reconstruction makes the selected residues an injective code for the centered alphabet. -/
theorem partition_le_code {h r : ℕ} (a : Fin r → Fin h)
    (c : Fin h → Fin r → ZMod 3329) {β : ℝ} (hβ : 0 < β) :
    partition a c β ≤ ∑ x : Fin r → ZMod 3329, ∏ i, weight β (∑ j, c i j*x j) := by
  let V := {v : Scalar h // satisfies a c v}
  let f (v : V) (j : Fin r) : ZMod 3329 := (v.val (a j)).val
  have hf : Function.Injective f := by
    intro v w he
    apply Subtype.ext
    funext i
    apply Subtype.ext
    apply centered_intCast_injective (mem_Icc.mp (v.val i).property)
      (mem_Icc.mp (w.val i).property)
    rw [v.property i, w.property i]
    apply sum_congr rfl
    intro j _
    exact congrArg (fun t ↦ c i j*t) (congrFun he j)
  let W (x : Fin r → ZMod 3329) : ℝ := ∏ i, weight β (∑ j, c i j*x j)
  have hW (x : Fin r → ZMod 3329) : 0 ≤ W x :=
    prod_nonneg (fun _ _ ↦ weight_nonneg _ _)
  have ht (v : V) : Real.exp (-β * energy v.val) ≤ W (f v) := by
    have he : Real.exp (-β * energy v.val) =
        ∏ i, Real.exp (-β*((v.val i).val : ℝ)^2) := by
      rw [← Real.exp_sum]
      congr 1
      simp [energy, mul_sum]
    rw [he]
    apply prod_le_prod₀ (fun _ _ ↦ (Real.exp_pos _).le)
    intro i _
    have hh := term_le_weight (q := 3329) hβ (v.val i).val
    simpa only [v.property i] using hh
  calc
    partition a c β ≤ ∑ v : V, W (f v) := sum_le_sum (fun v _ ↦ ht v)
    _ = ∑ x ∈ univ.image f, W x := (sum_image (fun _ _ _ _ h ↦ hf h)).symm
    _ ≤ ∑ x, W x := sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun x _ _ ↦ hW x)

/-- The small-determinant dual estimate now bounds the original scalar partition. -/
theorem partition_le_of_small_dual_det
    (p : SlackMomentCertificate.CoefficientEncoding 7 4)
    (hp : p ∈ SlackMomentCertificate.admissibleEncodings 7 4)
    (b : Fin 3 → Fin 7 → ℤ)
    (hb : ∀ i j, ∑ k, (b i k : ZMod 3329) * p.2 k j = 0)
    (hi : LinearIndependent ℝ (fun j ↦ DualMinorDivisibility.dualLift (b j)))
    (hdet : (Matrix.gram ℝ (fun j ↦ DualMinorDivisibility.dualLift (b j))).det ≤ 13000)
    {β : ℝ} (hβ : 0 < β) (hα : 101/2000 ≤ Real.pi^2/(β*(3329 : ℝ)^2)) :
    partition p.1 p.2 β ≤
      (Real.sqrt (Real.pi/(β*(3329 : ℝ)^2)))^7 * (3329 : ℝ)^4 * 106 := by
  exact (partition_le_code p.1 p.2 hβ).trans
    (DualMinorDivisibility.coefficient_code_le_of_small_det p hp b hb hi hdet hβ hα)

end SigabaNeo.Wall1.AffineCoefficientPartition
#print axioms SigabaNeo.Wall1.AffineCoefficientPartition.partition_le_code

#print axioms SigabaNeo.Wall1.AffineCoefficientPartition.partition_le_of_small_dual_det
