import Definitions.Def_LatticeAttack_Research_Wall1_RectangularLLLProfile
import Definitions.Def_LatticeAttack_Research_Wall1_DualTernaryGramLower

set_option autoImplicit true

/-! Existence of an LLL-reduced integer generating family for the full fiber lattice. -/
noncomputable section
namespace SigabaNeo.Wall1.DualMinorDivisibility
open Submodule Module InnerProductSpace
open SigabaNeo.LLL.Algorithm
open scoped Classical

/-- The full fiber lattice has an independent reduced integer generating triple
whose orthogonal squared lengths satisfy the required floors 4, 2, 1. -/
theorem exists_reduced_dual_fiber
    (p : SlackMomentCertificate.CoefficientEncoding 7 4)
    (hp : p ∈ SlackMomentCertificate.admissibleEncodings 7 4)
    (b : Fin 3 → Fin 7 → ℤ)
    (hb : ∀ i j, ∑ k, (b i k : ZMod 3329) * p.2 k j = 0)
    (hi : LinearIndependent ℝ (fun j ↦ dualLift (b j))) :
    ∃ C : Rows 3 7, Reduced C ∧
      span ℤ (Set.range (realRows C)) = dualFiberLattice p b ∧
      LinearIndependent ℝ (realRows C) ∧
      4 ≤ ‖gramSchmidt ℝ (realRows C) 0‖^2 ∧
      2 ≤ ‖gramSchmidt ℝ (realRows C) 1‖^2 ∧
      1 ≤ ‖gramSchmidt ℝ (realRows C) 2‖^2 := by
  let a := dualFiberBasis p b hb hi
  have hsA : span ℤ (Set.range (fun i ↦ (a i).val)) = dualFiberLattice p b := by
    have h := congrArg (Submodule.map (dualFiberLattice p b).subtype) a.span_eq
    simpa only [Submodule.map_span, ← Set.range_comp, Function.comp_def,
      Submodule.coe_subtype, Submodule.map_subtype_top] using h
  have hex (i : Fin 3) : ∃ v ∈ integerDual p, dualLiftLinear v = (a i).val :=
    (a i).property.1
  choose B hB hrow using hex
  have hrows : realRows B = fun i ↦ (a i).val := by
    funext i
    rw [← hrow i]
    ext k
    simp [realRows, realVec, rationalRow, dualLiftLinear, dualLift]
  have hsB : span ℤ (Set.range (realRows B)) = dualFiberLattice p b := by
    rw [hrows]
    exact hsA
  have hRB : LinearIndependent ℝ (realRows B) := by
    apply linearIndependent_iff_card_eq_finrank_span.mpr
    rw [Set.finrank, ← span_span_of_tower ℤ ℝ, hsB, dualFiberLattice_span p b hb]
    exact (finrank_span_eq_card hi).symm
  have hZB : LinearIndependent ℤ B := by
    apply LinearIndependent.of_comp dualLiftLinear
    have hZ := a.linearIndependent.map' (dualFiberLattice p b).subtype (ker_subtype _)
    convert hZ using 1
    funext i
    exact hrow i
  obtain ⟨C,hred,_,hspan,hRC⟩ := exists_reduced_rectangular B hZB hRB
  have hsC : span ℤ (Set.range (realRows C)) = dualFiberLattice p b := hspan.trans hsB
  have hm : realRows C 0 ∈ dualLattice p := by
    have h : realRows C 0 ∈ dualFiberLattice p b := by
      rw [← hsC]
      exact subset_span ⟨0,rfl⟩
    exact h.1
  have h0 := dualLattice_sq_min p hp (realRows C 0) hm (hRC.ne_zero 0)
  exact ⟨C,hred,hsC,hRC,reduced_ternary_energy_floors C hred h0⟩

end SigabaNeo.Wall1.DualMinorDivisibility
#print axioms SigabaNeo.Wall1.DualMinorDivisibility.exists_reduced_dual_fiber
