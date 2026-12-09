import Definitions.Def_Foundations_BonehBoyen

open Foundations Foundations.BonehBoyen

theorem solution {F : Type} [Field F] (cs : List F) (a c w : F)
    (hv : w * (a+c) = evalPoly a cs) (hf : evalPoly (-c) cs ≠ 0) :
    a+c ≠ 0 ∧ (w - quotientEval a (-c) cs) / evalPoly (-c) cs = (a+c)⁻¹ := by
  have hd : ∀ l : List F, evalPoly a l - evalPoly (-c) l = (a+c)*quotientEval a (-c) l := by
    intro l
    induction l with
    | nil => simp [evalPoly, quotientEval]
    | cons k l ih =>
      simp only [evalPoly, quotientEval]
      linear_combination a * ih
  have h : (w-quotientEval a (-c) cs)*(a+c) = evalPoly (-c) cs := by
    linear_combination hv + hd cs
  have hn : a+c ≠ 0 := fun hz => hf (by simpa [hz] using h.symm)
  exact ⟨hn, by field_simp [hn,hf]; linear_combination h⟩
