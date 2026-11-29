import Definitions.Def_Open_HighSparkGapSVP_V2

open OpenProblems.HighSparkGapSVP_V2

theorem solution {m n D : ℕ}
    (A B : Matrix (Fin m) (Fin n) (ZMod 2))
    (base : ∀ x : Fin n → ZMod 2, x ≠ 0 → (A+B).mulVec x = 0 → D ≤ hammingWeightModQ x)
    (v : Fin (n+n) → ZMod 2) (hv : v ≠ 0)
    (checks : ((Matrix.fromBlocks A B B A).submatrix finSumFinEquiv.symm finSumFinEquiv.symm).mulVec v = 0) :
    D ≤ hammingWeightModQ v := by
  let x := fun i : Fin n => v (Fin.castAdd n i)
  let y := fun i : Fin n => v (Fin.natAdd n i)
  have splitVec : Fin.append x y = v := Fin.append_castAdd_natAdd
  have wt : hammingWeightModQ v = hammingWeightModQ x + hammingWeightModQ y := by
    rw [← splitVec]
    simp only [hammingWeightModQ, Finset.card_filter]
    rw [Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right]
  have first : A.mulVec x + B.mulVec y = 0 := by
    funext i
    have hi := congrFun checks (Fin.castAdd m i)
    change ∑ j, (Matrix.fromBlocks A B B A).submatrix _ _ (Fin.castAdd m i) j * v j = 0 at hi
    rw [Fin.sum_univ_add] at hi
    simpa only [Pi.add_apply, Pi.zero_apply, Matrix.mulVec, dotProduct, x, y, Matrix.submatrix_apply, finSumFinEquiv_symm_apply_castAdd,
      finSumFinEquiv_symm_apply_natAdd, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂] using hi
  have second : B.mulVec x + A.mulVec y = 0 := by
    funext i
    have hi := congrFun checks (Fin.natAdd m i)
    change ∑ j, (Matrix.fromBlocks A B B A).submatrix _ _ (Fin.natAdd m i) j * v j = 0 at hi
    rw [Fin.sum_univ_add] at hi
    simpa only [Pi.add_apply, Pi.zero_apply, Matrix.mulVec, dotProduct, x, y, Matrix.submatrix_apply, finSumFinEquiv_symm_apply_castAdd,
      finSumFinEquiv_symm_apply_natAdd, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂] using hi
  rw [wt]
  by_cases hxy : x+y = 0
  · have equal : x = y := by
      funext i
      have charTwo : ∀ a b : ZMod 2, a+b=0 → a=b := by decide
      exact charTwo _ _ (congrFun hxy i)
    have hx : x ≠ 0 := by
      intro hzero
      apply hv
      rw [←splitVec, ←equal, hzero]
      funext i
      induction i using Fin.addCases <;> simp only [Fin.append_left, Fin.append_right, Pi.zero_apply]
    have chk : (A+B).mulVec x = 0 := by
      rw [Matrix.add_mulVec, equal]
      simpa only [equal] using first
    exact (base x hx chk).trans (Nat.le_add_right _ _)
  · have chk : (A+B).mulVec (x+y)=0 := by
      rw [Matrix.add_mulVec, Matrix.mulVec_add, Matrix.mulVec_add]
      calc
        _ = (A.mulVec x + B.mulVec y) + (B.mulVec x + A.mulVec y) := by abel
        _ = 0 := by rw [first, second, add_zero]
    apply (base (x+y) hxy chk).trans
    simp only [hammingWeightModQ, Finset.card_filter, ← Finset.sum_add_distrib, Pi.add_apply]
    apply Finset.sum_le_sum
    intro i _
    by_cases hx : x i = 0
    · simp [hx]
    · by_cases hy : y i = 0
      · simp [hy]
      · simp [hx, hy]
        split <;> decide
