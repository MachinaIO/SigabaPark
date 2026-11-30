import Definitions.Def_Foundations_RainbowTableMultiplicity

open Foundations RainbowTable RainbowTableMultiplicity

theorem Foundations.RainbowTable.coverage_lower_bound
    (step : ℕ → Word → Word) (n t : ℕ) (starts : List Word)
    (hw : ∀ i w, w.length=n → (step i w).length=n) (hs : ∀ w ∈ starts, w.length=n) :
    let xs := positions step starts t
    ((starts.length*t : ℕ) : ENNReal)^2 ≤
      (2:ENNReal)^n * (uniformWord n).toOuterMeasure (xs.toFinset : Set Word) * energy xs := by
  sorry
