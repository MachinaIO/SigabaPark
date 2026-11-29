import Definitions.Def_LatticeAttack_Research_Wall1_CoefficientCongruenceLattice
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

set_option autoImplicit true

/-! The coefficient generator matrix in selected/complementary coordinates. -/
noncomputable section
namespace SigabaNeo.Wall1.CoefficientCongruenceLattice
open Finset Matrix
open scoped Classical

abbrev SplitIndex {h r : ℕ} (a : Fin r ↪ Fin h) :=
  Fin r ⊕ {i : Fin h // i ∉ Set.range a}

/-- Integer generator matrix after placing selected coordinates first. -/
def splitGenerator {h r : ℕ} (a : Fin r ↪ Fin h) (L : Fin h → Fin r → ℤ) :
    Matrix (SplitIndex a) (SplitIndex a) ℤ :=
  Matrix.fromBlocks 1 0 (Matrix.of (fun i j ↦ L i.val j)) (Matrix.diagonal (fun _ ↦ (3329 : ℤ)))

/-- This block matrix acts exactly as the original integer encoding. -/
theorem splitGenerator_mulVec {h r : ℕ} (a : Fin r ↪ Fin h)
    (L : Fin h → Fin r → ℤ) (hL : ∀ i j, L (a i) j = if i = j then 1 else 0)
    (z : Coordinates a) :
    (splitGenerator a L) *ᵥ (Sum.elim z.1 z.2) =
      Sum.elim (fun i ↦ encode a L z (a i)) (fun i ↦ encode a L z i.val) := by
  rw [splitGenerator, Matrix.fromBlocks_mulVec]
  funext i
  cases i with
  | inl i => simp [encode_basis a L hL]
  | inr i =>
    simp [encode, Matrix.mulVec, dotProduct, Matrix.diagonal]
    intro j hj
    exact (i.property ⟨j,hj⟩).elim

/-- There are exactly h-r complementary coordinates. -/
theorem complement_card {h r : ℕ} (a : Fin r ↪ Fin h) :
    Fintype.card {i : Fin h // i ∉ Set.range a} = h-r := by
  change Fintype.card ↥((Set.range a)ᶜ) = h-r
  rw [Fintype.card_compl_set, Fintype.card_range a]
  simp only [Fintype.card_fin]

/-- Exact determinant in split coordinates; no analytic assumptions are used. -/
theorem splitGenerator_det {h r : ℕ} (a : Fin r ↪ Fin h)
    (L : Fin h → Fin r → ℤ) :
    (splitGenerator a L).det = (3329 : ℤ)^(h-r) := by
  rw [splitGenerator, Matrix.det_fromBlocks_zero₁₂]
  simp only [Matrix.det_one, one_mul, Matrix.det_diagonal, prod_const, card_univ,
    complement_card]

/-- For seven rows and four selected coordinates the determinant is q cubed. -/
theorem splitGenerator_det_seven_four (a : Fin 4 ↪ Fin 7) (L : Fin 7 → Fin 4 → ℤ) :
    (splitGenerator a L).det = (3329 : ℤ)^3 := splitGenerator_det a L

end SigabaNeo.Wall1.CoefficientCongruenceLattice
#print axioms SigabaNeo.Wall1.CoefficientCongruenceLattice.splitGenerator_mulVec
#print axioms SigabaNeo.Wall1.CoefficientCongruenceLattice.splitGenerator_det_seven_four
