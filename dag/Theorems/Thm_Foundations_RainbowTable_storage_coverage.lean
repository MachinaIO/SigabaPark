import Definitions.Def_Foundations_RainbowTable

open Foundations Foundations.RainbowTable

theorem Foundations.RainbowTable.storage_coverage
    (step : ℕ → Word → Word) (n t : ℕ) (rows : List (Word × Word))
    (width : ∀ r ∈ rows, r.1.length=n ∧ r.2.length=n) :
    (serialize rows).length = rows.length * (2*n) ∧
      (uniformWord n).toOuterMeasure ((rows.flatMap (fun r => cells step r.1 0 t)).toFinset :
        Set Word) ≤ (rows.length * t : ℕ) * ((1 : ENNReal) / 2^n) := by
  sorry
