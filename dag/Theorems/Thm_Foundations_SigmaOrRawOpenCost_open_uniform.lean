import Definitions.Def_Foundations_SigmaOrRawOpenCost

namespace Foundations.SigmaOrRawOpenCost
open SigabaNeo ShamirRoot MerkleBounds SigmaOrRawOpening

theorem open_uniform : ∃ K d : ℕ,∀ i : Args,(machine i.i i.M).cost≤K*(size i+1)^d := by
  sorry

end Foundations.SigmaOrRawOpenCost
