import Definitions.Def_WE_NPAtlas

open AdvancedEncryption.WE.NPAtlas

theorem solution :
    ∃ X : Matrix (Fin 2) (Fin 2) (ZMod 3),
      X 0 0 = 1 ∧
      quadEval !![(1 : ZMod 3), 0; 0, 1] X = 0 ∧
      ∀ x : Fin 2 → ZMod 3,
        ¬ (rankOneMatrix x 0 0 = 1 ∧
           quadEval !![(1 : ZMod 3), 0; 0, 1] (rankOneMatrix x) = 0) := by
  refine ⟨!![(1 : ZMod 3), 0; 0, 2], by decide, by decide, ?_⟩
  intro x ⟨hx0, hq⟩
  have h0 : x 0 * x 0 = 1 := hx0
  have hq' : x 0 * x 0 + x 1 * x 1 = 0 := by
    simpa [quadEval, rankOneMatrix, Fin.sum_univ_two] using hq
  have hfalse : ∀ a b : ZMod 3, ¬ (a * a = 1 ∧ a * a + b * b = 0) := by decide
  exact hfalse (x 0) (x 1) ⟨h0, hq'⟩
