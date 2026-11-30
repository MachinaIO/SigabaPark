import Definitions.Def_Foundations_MerklePuzzle

open Foundations.MerklePuzzle

theorem Foundations.MerklePuzzle.hidden_pair_query_bound
    (L K Q : ℕ) (ask : List Bool → Fin L × Fin K) :
    (Finset.univ.filter (fun t => hit ask t Q [] = true)).card ≤ Q ∧
      Fintype.card (Fin L × Fin K) = L*K := by
  sorry
