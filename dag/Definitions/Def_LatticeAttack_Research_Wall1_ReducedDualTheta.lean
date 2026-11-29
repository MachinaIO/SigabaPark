import Definitions.Def_LatticeAttack_Research_Wall1_ReducedDualFiber
import Definitions.Def_LatticeAttack_Research_Wall1_TernaryLLLGram
import Definitions.Def_LatticeAttack_Research_Wall1_TernaryTheta87

set_option autoImplicit true

/-! The full dual fiber admits a reduced generating triple with theta product at most 87. -/
noncomputable section
namespace SigabaNeo.Wall1.DualMinorDivisibility
open Submodule Module InnerProductSpace
open SigabaNeo.LLL.Algorithm

/-- The determinant condition follows from membership in the integer dual lattice. -/
theorem dual_rows_orthogonal_product_lower
    (p : SlackMomentCertificate.CoefficientEncoding 7 4)
    (hp : p ∈ SlackMomentCertificate.admissibleEncodings 7 4)
    (C : Rows 3 7) (hm : ∀ i, realRows C i ∈ dualLattice p)
    (hi : LinearIndependent ℝ (realRows C)) :
    (32 : ℝ) ≤ ‖gramSchmidt ℝ (realRows C) 0‖^2 *
      ‖gramSchmidt ℝ (realRows C) 1‖^2 * ‖gramSchmidt ℝ (realRows C) 2‖^2 := by
  have hnon : dualLattice p ≠ ⊥ := by
    intro hz
    have h := hm 0
    rw [hz, mem_bot] at h
    exact hi.ne_zero 0 h
  obtain ⟨v,hv,_⟩ := TerminalProjection.exists_orderedShortest (dualLattice p)
    (fun _ ↦ (0 : ℕ)) hnon
  have hmin := dualLattice_sq_min p hp v hv.1 hv.2.1
  have hg := ControlledPlane.ternary_shortest (dualLattice p) hv (realRows C) hm hi
  have hpow := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 4) hmin 3
  norm_num at hpow
  rw [← pow_mul] at hpow
  norm_num at hpow
  rw [ternary_gram_eq_orthogonal_product] at hg
  linarith

/-- No extra orthogonal-length or determinant hypothesis is needed for this product bound. -/
theorem exists_reduced_dual_theta
    (p : SlackMomentCertificate.CoefficientEncoding 7 4)
    (hp : p ∈ SlackMomentCertificate.admissibleEncodings 7 4)
    (b : Fin 3 → Fin 7 → ℤ)
    (hb : ∀ i j, ∑ k, (b i k : ZMod 3329) * p.2 k j = 0)
    (hi : LinearIndependent ℝ (fun j ↦ dualLift (b j))) :
    ∃ C : Rows 3 7, Reduced C ∧
      span ℤ (Set.range (realRows C)) = dualFiberLattice p b ∧
      LinearIndependent ℝ (realRows C) ∧
      ∀ α : ℝ, 101/2000 ≤ α →
        thetaFactor (α * ‖gramSchmidt ℝ (realRows C) 0‖^2) *
        thetaFactor (α * ‖gramSchmidt ℝ (realRows C) 1‖^2) *
        thetaFactor (α * ‖gramSchmidt ℝ (realRows C) 2‖^2) ≤ 87 := by
  obtain ⟨C,hr,hs,hli,h0,h1,h2⟩ := exists_reduced_dual_fiber p hp b hb hi
  have hm (i : Fin 3) : realRows C i ∈ dualLattice p := by
    have h : realRows C i ∈ dualFiberLattice p b := by
      rw [← hs]
      exact subset_span ⟨i,rfl⟩
    exact h.1
  have hprod := dual_rows_orthogonal_product_lower p hp C hm hli
  exact ⟨C,hr,hs,hli,fun _ ha ↦ ternary_theta_le_87 ha h0 h1 h2 hprod⟩

end SigabaNeo.Wall1.DualMinorDivisibility
#print axioms SigabaNeo.Wall1.DualMinorDivisibility.exists_reduced_dual_theta
