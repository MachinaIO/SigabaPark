import Definitions.Def_Foundations_ThresholdGapGames

open Foundations.ThresholdGapGames

theorem Foundations.ThresholdGapGames.query_accounting (s : State) (d : List Bool) (t i : ℕ) :
    (d ∉ s.challenged → next s d i=s) ∧
    (d ∈ s.challenged → allowed s t d i → (s.corrupt ∪ (next s d i).used d).card<t) ∧
    (i ∈ s.used d → (s.corrupt ∪ s.used d).card<t → allowed s t d i) := by
  sorry
