import Definitions.Def_Foundations_RainbowTable

open Foundations.RainbowTable

theorem Foundations.RainbowTable.preprocessing_cost
    (n t : ℕ) (step : ℕ → Word → Word)
    (width : ∀ i w, w.length=n → (step i w).length=n)
    (starts : List Word) (hs : ∀ x ∈ starts, x.length=n) :
    (prepare step t starts).2 = starts.length*t ∧
      (serialize (prepare step t starts).1).length = starts.length*(2*n) := by
  sorry
