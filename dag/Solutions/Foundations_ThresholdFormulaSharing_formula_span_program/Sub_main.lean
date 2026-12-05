import Definitions.Def_Foundations_ThresholdFormulaSharing

open Foundations.ThresholdFormulaSharing

theorem solution {q d : ℕ} [Fact q.Prime] {I : Type} (f : Formula I d)
    (h : Fintype.card (Leaf f)<q) :
    Module.finrank (ZMod q) (Space (q := q) f) ≤ Fintype.card (Leaf f) ∧
    ∀ J : Set I, accepts J f ↔ target (q := q) f ∈ Submodule.span (ZMod q)
      (Set.range fun j : {j : Leaf f // label f j ∈ J} => row f j.val) := by
  exact ⟨dimension f (fits_of_size f h),recognizes f (fits_of_size f h)⟩
