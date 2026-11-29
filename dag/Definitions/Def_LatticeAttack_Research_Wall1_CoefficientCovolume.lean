import Definitions.Def_LatticeAttack_Research_Wall1_CoefficientGeneratorDet
import Mathlib.Algebra.Module.ZLattice.Covolume
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

set_option autoImplicit true

/-! Measure-theoretic covolume of the coefficient generators in split coordinates. -/
noncomputable section
namespace SigabaNeo.Wall1.CoefficientCongruenceLattice
open Matrix Module Submodule
open scoped Classical

/-- The integer span of the columns of an invertible real matrix has covolume |det|. -/
theorem column_span_covolume {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (hM : M.det ≠ 0) :
    ZLattice.covolume (span ℤ (Set.range M.col)) = |M.det| := by
  let e := Matrix.toLinearEquiv (Pi.basisFun ℝ ι) M (isUnit_iff_ne_zero.mpr hM)
  let b := (Pi.basisFun ℝ ι).map e
  have hb : (b : ι → (ι → ℝ)) = M.col := by
    funext i
    simp [b, e, Matrix.toLinearEquiv_apply, Matrix.toLin_eq_toLin',
      Matrix.toLin'_apply, Matrix.mulVec_single_one]
  have h := ZLattice.covolume_eq_det (span ℤ (Set.range b)) (b.restrictScalars ℤ)
  have hm : Matrix.of ((↑) ∘ (b.restrictScalars ℤ)) = M.transpose := by
    ext i j
    simp only [Matrix.of_apply, Function.comp_apply, Basis.restrictScalars_apply]
    rw [show b i = M.col i from congrFun hb i]
    rfl
  rw [hm, Matrix.det_transpose] at h
  simpa only [hb] using h

/-- Real coefficient generator matrix. -/
def realSplitGenerator {h r : ℕ} (a : Fin r ↪ Fin h) (L : Fin h → Fin r → ℤ) :
    Matrix (SplitIndex a) (SplitIndex a) ℝ :=
  (splitGenerator a L).map (fun z ↦ (z : ℝ))

/-- The actual split-coordinate coefficient lattice has covolume q^(h-r). -/
theorem split_coefficient_covolume {h r : ℕ} (a : Fin r ↪ Fin h)
    (L : Fin h → Fin r → ℤ) :
    ZLattice.covolume (span ℤ (Set.range (realSplitGenerator a L).col)) =
      (3329 : ℝ)^(h-r) := by
  have hd : (realSplitGenerator a L).det = (3329 : ℝ)^(h-r) := by
    rw [realSplitGenerator, ← Int.cast_det, splitGenerator_det]
    push_cast
    rfl
  rw [column_span_covolume _ (by rw [hd]; positivity), hd, abs_of_nonneg (by positivity)]

end SigabaNeo.Wall1.CoefficientCongruenceLattice
#print axioms SigabaNeo.Wall1.CoefficientCongruenceLattice.split_coefficient_covolume
