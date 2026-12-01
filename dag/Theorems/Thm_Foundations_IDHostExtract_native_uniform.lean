import Definitions.Def_Foundations_IDHostExtract

open Foundations.IDHostExtract

/-- A single closed tape machine for both replays and the extraction postprocessor, with an ordinary public input. -/
theorem Foundations.IDHostExtract.native_uniform : ∃ K d : ℕ,∀ k : Config,(machine k).cost≤K*(size k+1)^d := by
  sorry
