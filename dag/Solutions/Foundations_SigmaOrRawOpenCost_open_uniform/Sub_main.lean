import Definitions.Def_Foundations_SigmaOrRawOpenCost

namespace Foundations.SigmaOrRawOpenCost
open SigabaNeo ShamirRoot MerkleBounds SigmaOrRawOpening

theorem _root_.solution : ∃ K d : ℕ,∀ i : Args,(machine i.i i.M).cost≤K*(size i+1)^d := by
  apply uniform <;> assumption

end Foundations.SigmaOrRawOpenCost
