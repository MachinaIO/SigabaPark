import Definitions.Def_LatticeAttack_Research_Wall1_AffineFiberCard
import Definitions.Def_LatticeAttack_Research_Wall1_RedundantRowRelation

set_option autoImplicit true

/-! Compatible outputs on a retained row span are uniquely determined by the input. -/
noncomputable section
namespace SigabaNeo.Wall1.CompatibleExtensionCard
open Matrix Submodule
variable {K : Type*} [Field K] {ι κ μ : Type*} [Fintype κ]

/-- Two solutions of a retained system agree on every vector in its row span. -/
theorem dot_eq_of_mem_rowSpan (A : Matrix ι κ K) (u : κ → K)
    (hu : u ∈ span K (Set.range A.row)) (w w' : κ → K)
    (hw : A *ᵥ w = A *ᵥ w') : u ⬝ᵥ w = u ⬝ᵥ w' := by
  induction hu using Submodule.span_induction with
  | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact congrFun hw i
  | zero => simp
  | add x y hx hy ihx ihy => simp [add_dotProduct, ihx, ihy]
  | smul a x hx ih => simp [smul_dotProduct, ih]

/-- A possible added input and output, with witnesses solving all retained equations. -/
def Extension (A : Matrix ι κ K) (B : μ → ι → K) (i : κ) :=
  {p : (κ → K) × (μ → K) //
    p.1 ∈ span K (Set.range A.row) ∧ p.1 i = 1 ∧
    ∀ j, ∃ w, A *ᵥ w = B j ∧ p.1 ⬝ᵥ w = p.2 j}

/-- Forgetting the output is injective for rank-preserving compatible extensions. -/
theorem input_injective (A : Matrix ι κ K) (B : μ → ι → K) (i : κ) :
    Function.Injective (fun p : Extension A B i ↦ p.1.1) := by
  intro p t h
  change p.1.1 = t.1.1 at h
  apply Subtype.ext
  apply Prod.ext h
  funext j
  obtain ⟨w, hw, hp⟩ := p.2.2.2 j
  obtain ⟨v, hv, ht⟩ := t.2.2.2 j
  rw [← hp, ← ht, ← h]
  exact dot_eq_of_mem_rowSpan A p.1.1 p.2.1 w v (hw.trans hv.symm)

/-- Compatible rank-preserving extensions have at most q^(r-1) choices. -/
theorem card_extension_le [Finite K] (A : Matrix ι κ K) (B : μ → ι → K)
    (i : κ) (a : span K (Set.range A.row)) (ha : a.1 i = 1) :
    Nat.card (Extension A B i) ≤
      Nat.card K ^ (Module.finrank K (span K (Set.range A.row)) - 1) := by
  let encode (p : Extension A B i) : span K (Set.range A.row) := ⟨p.1.1, p.2.1⟩
  apply AffineFiberCard.card_candidates_le _ i a ha encode
  · intro p t h
    exact input_injective A B i (congrArg Subtype.val h)
  · intro p
    exact p.2.2.1

/-- A compatible deleted row gives an extension of the retained system. -/
theorem deleted_row_mem_extension {n : ℕ} (M : Matrix (Fin (n+1)) κ K)
    (B : μ → Fin (n+1) → K) (j : Fin (n+1)) (i : κ)
    (hs : M.row j ∈ span K (Set.range (M.submatrix j.succAbove id).row))
    (hi : M j i = 1) (hc : ∀ l, B l ∈ LinearMap.range M.mulVecLin) :
    (M.row j, fun l ↦ B l j) ∈
      {p | p.1 ∈ span K (Set.range (M.submatrix j.succAbove id).row) ∧
        p.1 i = 1 ∧ ∀ l, ∃ w,
          (M.submatrix j.succAbove id) *ᵥ w = (fun t ↦ B l (j.succAbove t)) ∧
          p.1 ⬝ᵥ w = p.2 l} := by
  refine ⟨hs, hi, ?_⟩
  intro l
  obtain ⟨w, hw⟩ := hc l
  refine ⟨w, ?_, ?_⟩
  · funext t
    exact congrFun hw (j.succAbove t)
  · exact congrFun hw j

/-- Every dependent compatible augmented family has a deletion counted by the extension bound. -/
theorem exists_counted_deletion {n r : ℕ} (M : Matrix (Fin (n+1)) (Fin r) K)
    (B : μ → Fin (n+1) → K) (i : Fin r) (hi : ∀ j, M j i = 1)
    (hr : M.rank < n+1) (hc : ∀ l, B l ∈ LinearMap.range M.mulVecLin) :
    ∃ j : Fin (n+1), (M.submatrix j.succAbove id).rank = M.rank ∧
      ∃ p : Extension (M.submatrix j.succAbove id)
        (fun l t ↦ B l (j.succAbove t)) i,
        p.1 = (M.row j, fun l ↦ B l j) := by
  obtain ⟨j, c, hj, hs, hdel⟩ :=
    RedundantRowRelation.exists_normalized_deletion M hr
  have hm : M.row j ∈ span K (Set.range (M.submatrix j.succAbove id).row) := by
    rw [RedundantRowRelation.deleted_span_eq M j c hj hs]
    exact subset_span ⟨j, rfl⟩
  exact ⟨j, hdel, ⟨_, deleted_row_mem_extension M B j i hm (hi j) hc⟩, rfl⟩

end SigabaNeo.Wall1.CompatibleExtensionCard
#print axioms SigabaNeo.Wall1.CompatibleExtensionCard.card_extension_le
#print axioms SigabaNeo.Wall1.CompatibleExtensionCard.deleted_row_mem_extension
#print axioms SigabaNeo.Wall1.CompatibleExtensionCard.exists_counted_deletion
