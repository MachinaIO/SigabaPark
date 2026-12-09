import Definitions.Def_Foundations_MerklePuzzle

open Foundations.MerklePuzzle

theorem solution
    (L K Q : ℕ) (ask : List Bool → Fin L × Fin K) :
    (Finset.univ.filter (fun t => hit ask t Q [] = true)).card ≤ Q ∧
      Fintype.card (Fin L × Fin K) = L*K := by
  have eq : Finset.univ.filter (fun t => hit ask t Q [] = true) = (misses ask Q []).toFinset := by
    ext t
    simp [hit_iff]
  rw [eq]
  exact ⟨(List.toFinset_card_le _).trans (misses_length ask Q []).le, by simp⟩
