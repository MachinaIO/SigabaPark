import Definitions.Def_LatticeAttack_Research_Wall1_DualGaussianFibers
import Mathlib.Algebra.Module.ZLattice.Basic

set_option autoImplicit true

/-! The full integer dual lattice inside the chosen real three-dimensional span. -/
noncomputable section
namespace SigabaNeo.Wall1.DualMinorDivisibility
open Finset Submodule Module
open scoped Classical

/-- Integral vectors satisfying the modular dual equations. -/
def integerDual (p : SlackMomentCertificate.CoefficientEncoding 7 4) :
    Submodule ℤ (Fin 7 → ℤ) where
  carrier := {w | ∀ j, ∑ k, (w k : ZMod 3329) * p.2 k j = 0}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy j
    simp only [Pi.add_apply, Int.cast_add, add_mul, sum_add_distrib, hx j, hy j, add_zero]
  smul_mem' := by
    intro a x hx j
    simp only [Pi.smul_apply, smul_eq_mul, Int.cast_mul, mul_assoc, ← mul_sum, hx j, mul_zero]

/-- Integral linear map into Euclidean space. -/
def dualLiftLinear : (Fin 7 → ℤ) →ₗ[ℤ] EuclideanSpace ℝ (Fin 7) where
  toFun := dualLift
  map_add' := by intro x y; ext k; simp [dualLift]
  map_smul' := by intro a x; ext k; simp [dualLift]

/-- Full real realization of the integer dual code. -/
def dualLattice (p : SlackMomentCertificate.CoefficientEncoding 7 4) :
    Submodule ℤ (EuclideanSpace ℝ (Fin 7)) := (integerDual p).map dualLiftLinear

/-- All dual integer vectors in the real span, including any missing cosets of
 the integer span of the selected three vectors. -/
def dualFiberLattice (p : SlackMomentCertificate.CoefficientEncoding 7 4)
    (b : Fin 3 → Fin 7 → ℤ) : Submodule ℤ (EuclideanSpace ℝ (Fin 7)) :=
  dualLattice p ⊓ (span ℝ (Set.range (fun j ↦ dualLift (b j)))).restrictScalars ℤ

instance dualLattice_discrete (p : SlackMomentCertificate.CoefficientEncoding 7 4) :
    DiscreteTopology (dualLattice p) := by
  let e := (EuclideanSpace.basisFun (Fin 7) ℝ).toBasis
  apply DiscreteTopology.of_subset
    (inferInstance : DiscreteTopology (span ℤ (Set.range e)))
  rintro z ⟨w,hw,rfl⟩
  apply (e.mem_span_iff_repr_mem ℤ _).mpr
  intro k
  exact ⟨w k, rfl⟩

instance dualFiberLattice_discrete (p : SlackMomentCertificate.CoefficientEncoding 7 4)
    (b : Fin 3 → Fin 7 → ℤ) : DiscreteTopology (dualFiberLattice p b) :=
by
  apply DiscreteTopology.of_subset (inferInstance : DiscreteTopology (dualLattice p))
  intro x hx
  exact hx.1

/-- The full fiber lattice spans exactly the real span of the selected dual triple. -/
theorem dualFiberLattice_span (p : SlackMomentCertificate.CoefficientEncoding 7 4)
    (b : Fin 3 → Fin 7 → ℤ)
    (hb : ∀ i j, ∑ k, (b i k : ZMod 3329) * p.2 k j = 0) :
    span ℝ (dualFiberLattice p b : Set (EuclideanSpace ℝ (Fin 7))) =
      span ℝ (Set.range (fun j ↦ dualLift (b j))) := by
  apply le_antisymm
  · exact span_le.mpr (fun _ h ↦ h.2)
  · apply span_le.mpr
    rintro _ ⟨j,rfl⟩
    apply subset_span
    exact ⟨⟨b j, hb j, rfl⟩, subset_span ⟨j,rfl⟩⟩

/-- The integer rank of the full fiber lattice is three. -/
theorem dualFiberLattice_finrank (p : SlackMomentCertificate.CoefficientEncoding 7 4)
    (b : Fin 3 → Fin 7 → ℤ)
    (hb : ∀ i j, ∑ k, (b i k : ZMod 3329) * p.2 k j = 0)
    (hi : LinearIndependent ℝ (fun j ↦ dualLift (b j))) :
    finrank ℤ (dualFiberLattice p b) = 3 := by
  have hd : DiscreteTopology (span ℤ (dualFiberLattice p b : Set (EuclideanSpace ℝ (Fin 7)))) := by
    rw [Submodule.span_eq]
    infer_instance
  have hr := Real.finrank_eq_int_finrank_of_discrete hd
  simp only [Set.finrank] at hr
  rw [Submodule.span_eq (dualFiberLattice p b)] at hr
  rw [dualFiberLattice_span p b hb, finrank_span_eq_card hi] at hr
  simpa using hr.symm

/-- A three-element integer basis of the full fiber lattice exists, even when the
original three short vectors do not generate it integrally. -/
def dualFiberBasis (p : SlackMomentCertificate.CoefficientEncoding 7 4)
    (b : Fin 3 → Fin 7 → ℤ)
    (hb : ∀ i j, ∑ k, (b i k : ZMod 3329) * p.2 k j = 0)
    (hi : LinearIndependent ℝ (fun j ↦ dualLift (b j))) :
    Basis (Fin 3) ℤ (dualFiberLattice p b) :=
  (Module.Free.chooseBasis ℤ (dualFiberLattice p b)).reindex
    (Fintype.equivFinOfCardEq
      ((Module.finrank_eq_card_chooseBasisIndex ℤ (dualFiberLattice p b)).symm.trans
        (dualFiberLattice_finrank p b hb hi)))

/-- Differences within a residual fiber belong to the full fiber lattice. -/
theorem dual_fiber_difference_mem
    (p : SlackMomentCertificate.CoefficientEncoding 7 4) (b : Fin 3 → Fin 7 → ℤ)
    (u v : Fin 7 → ℤ) (hu : u ∈ integerDual p) (hv : v ∈ integerDual p)
    (he : dualResidual b u = dualResidual b v) :
    dualLift (u - v) ∈ dualFiberLattice p b := by
  constructor
  · exact ⟨u-v, (integerDual p).sub_mem hu hv, rfl⟩
  · have hz : dualResidual b (u-v) = 0 := by rw [dualResidual_sub, he, sub_self]
    unfold dualResidual at hz
    exact Submodule.starProjection_eq_self_iff.mp (sub_eq_zero.mp hz).symm

end SigabaNeo.Wall1.DualMinorDivisibility
#print axioms SigabaNeo.Wall1.DualMinorDivisibility.dualFiberLattice_finrank

#print axioms SigabaNeo.Wall1.DualMinorDivisibility.dualFiberBasis

#print axioms SigabaNeo.Wall1.DualMinorDivisibility.dual_fiber_difference_mem
