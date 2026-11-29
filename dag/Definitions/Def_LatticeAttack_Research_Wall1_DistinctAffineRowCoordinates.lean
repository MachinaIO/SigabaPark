import Definitions.Def_LatticeAttack_Research_Wall1_RankPreservingDeletionMultiplicity
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

set_option autoImplicit true

/-! Distinct augmented rows admit distinct normalized coordinates in a selected row basis. -/
noncomputable section
namespace SigabaNeo.Wall1.DistinctAffineRowCoordinates
open Finset Matrix Submodule
open scoped Classical

/-- Encoding a rank-r augmented row family needs r coefficients per row, summing to one.
Distinctness is retained in coefficient space, independently of coordinate factorization. -/
theorem exists_distinct_normalized_coordinates {K : Type*} [Field K] {h n : ℕ}
    (M : Matrix (Fin h) (Fin (n+1)) K) (h1 : ∀ i, M i 0 = 1)
    (hinj : Function.Injective M.row) :
    ∃ a : Fin M.rank ↪ Fin h, ∃ c : Fin h → Fin M.rank → K,
      Function.Injective c ∧ (∀ i, ∑ j, c i j = 1) ∧
      (∀ j, c (a j) = Pi.single j 1) ∧
        ∀ i, ∑ j, c i j • M.row (a j) = M.row i := by
  obtain ⟨ι, b, hb, hspan, hli⟩ := exists_linearIndependent' K M.row
  letI : Fintype ι := Fintype.ofInjective b hb
  have hcard : Fintype.card ι = M.rank := by
    rw [rank_eq_finrank_span_row, ← hspan]
    exact (finrank_span_eq_card hli).symm
  let e : Fin M.rank ≃ ι := (Fintype.equivFinOfCardEq hcard).symm
  let a : Fin M.rank ↪ Fin h := ⟨fun j ↦ b (e j), hb.comp e.injective⟩
  have hrange : Set.range (fun j ↦ M.row (a j)) = Set.range (M.row ∘ b) := by
    ext x
    constructor
    · rintro ⟨j, rfl⟩
      exact ⟨e j, rfl⟩
    · rintro ⟨j, rfl⟩
      exact ⟨e.symm j, by simp [a]⟩
  have hex (i : Fin h) : ∃ c : Fin M.rank → K, ∑ j, c j • M.row (a j) = M.row i := by
    apply (mem_span_range_iff_exists_fun K).mp
    rw [hrange, hspan]
    exact subset_span ⟨i, rfl⟩
  choose c hc using hex
  refine ⟨a, c, ?_, ?_, ?_, hc⟩
  · intro i j hij
    apply hinj
    rw [← hc i, ← hc j, hij]
  · intro i
    have hz := congrFun (hc i) 0
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.row_apply, h1, mul_one] using hz
  · intro j
    have hl : LinearIndependent K (fun l ↦ M.row (a l)) := hli.comp e e.injective
    apply funext
    apply (Fintype.linearIndependent_iffₛ.mp hl) (c (a j)) (Pi.single j 1)
    simpa only [Pi.single_apply, ite_smul, one_smul, zero_smul, sum_ite_eq', mem_univ,
      if_true] using hc (a j)

/-- Compatible output columns use exactly the same coefficients as the input rows. -/
theorem compatible_output_coordinates {K : Type*} [Field K] {h n r m : ℕ}
    (M : Matrix (Fin h) (Fin n) K) (B : Matrix (Fin h) (Fin m) K)
    (a : Fin r → Fin h) (c : Fin h → Fin r → K)
    (hc : ∀ i, ∑ j, c i j • M.row (a j) = M.row i)
    (hB : ∀ l, (fun i ↦ B i l) ∈ LinearMap.range M.mulVecLin) :
    ∀ i l, ∑ j, c i j * B (a j) l = B i l := by
  intro i l
  obtain ⟨v, hv⟩ := hB l
  have hd := congrArg (fun row ↦ row ⬝ᵥ v) (hc i)
  simp only [sum_dotProduct, smul_dotProduct, smul_eq_mul] at hd
  have hv' (j : Fin h) : M.row j ⬝ᵥ v = B j l := congrFun hv j
  simpa only [hv'] using hd

end SigabaNeo.Wall1.DistinctAffineRowCoordinates
#print axioms SigabaNeo.Wall1.DistinctAffineRowCoordinates.exists_distinct_normalized_coordinates

#print axioms SigabaNeo.Wall1.DistinctAffineRowCoordinates.compatible_output_coordinates
