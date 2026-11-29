import Definitions.Def_LatticeAttack_Research_Wall1_DualFiberLattice
import Definitions.Def_LatticeAttack_Research_Wall1_ShortDualIntegerVectors
import Definitions.Def_LatticeAttack_Research_Wall1_ControlledTernaryCap

set_option autoImplicit true

/-! Uniform ternary covolume lower bound for the integer dual lattice. -/
noncomputable section
namespace SigabaNeo.Wall1.DualMinorDivisibility
open Finset Submodule

/-- Every nonzero vector of the real integer dual lattice has squared norm at least four. -/
theorem dualLattice_sq_min
    (p : SlackMomentCertificate.CoefficientEncoding 7 4)
    (hp : p ∈ SlackMomentCertificate.admissibleEncodings 7 4)
    (x : EuclideanSpace ℝ (Fin 7)) (hx : x ∈ dualLattice p) (hn : x ≠ 0) :
    (4 : ℝ) ≤ ‖x‖^2 := by
  obtain ⟨w,hw,rfl⟩ := hx
  have hw0 : w ≠ 0 := by
    intro hz
    apply hn
    rw [hz, map_zero]
  have h := NormalizedCoefficientDual.dual_integer_sq_min p.2
    (mem_filter.mp hp).2.1 (mem_filter.mp hp).2.2.1 w hw0 hw
  change (4 : ℝ) ≤ ‖dualLift w‖^2
  rw [EuclideanSpace.real_norm_sq_eq]
  change (4 : ℝ) ≤ ∑ i, (w i : ℝ)^2
  exact_mod_cast h

/-- Every independent triple of dual integer vectors has Gram determinant at least 32.
The triple need not be an integer basis of its full fiber lattice. -/
theorem dual_ternary_gram_lower
    (p : SlackMomentCertificate.CoefficientEncoding 7 4)
    (hp : p ∈ SlackMomentCertificate.admissibleEncodings 7 4)
    (b : Fin 3 → Fin 7 → ℤ)
    (hb : ∀ i j, ∑ k, (b i k : ZMod 3329) * p.2 k j = 0)
    (hi : LinearIndependent ℝ (fun i ↦ dualLift (b i))) :
    (32 : ℝ) ≤ (Matrix.gram ℝ (fun i ↦ dualLift (b i))).det := by
  have hm (i : Fin 3) : dualLift (b i) ∈ dualLattice p := ⟨b i,hb i,rfl⟩
  have hnon : dualLattice p ≠ ⊥ := by
    intro hz
    have h := hm 0
    rw [hz, mem_bot] at h
    exact hi.ne_zero 0 h
  obtain ⟨v,hv,_⟩ := TerminalProjection.exists_orderedShortest (dualLattice p)
    (fun _ ↦ (0 : ℕ)) hnon
  have hmin := dualLattice_sq_min p hp v hv.1 hv.2.1
  have hgram := ControlledPlane.ternary_shortest (dualLattice p) hv
    (fun i ↦ dualLift (b i)) hm hi
  have hpow := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 4) hmin 3
  norm_num at hpow
  rw [← pow_mul] at hpow
  norm_num at hpow
  linarith

end SigabaNeo.Wall1.DualMinorDivisibility
#print axioms SigabaNeo.Wall1.DualMinorDivisibility.dual_ternary_gram_lower
