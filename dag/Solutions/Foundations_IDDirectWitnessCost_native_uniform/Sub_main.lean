import Definitions.Def_Foundations_IDDirectWitnessCost

open SigabaNeo Foundations

/-- The physical rewind inverter has uniform polynomial cost including both the adversary and the witness extractor. -/
theorem solution : ∃ K d : ℕ,∀ p w h (A : Machine 3) (E : Machine),
    (IDDirectWitness.machine p w h A E).cost≤K*(w+h+A.cost+E.cost+1)^d := by
  exact Foundations.IDDirectWitnessCost.uniform
