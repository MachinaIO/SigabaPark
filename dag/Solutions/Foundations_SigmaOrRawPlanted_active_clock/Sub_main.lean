import Definitions.Def_Foundations_SigmaOrRawPlanted

namespace Foundations.SigmaOrRawPlanted
open SigabaNeo Cslib MerkleBounds SigmaAndABI SigmaOrRawClockRules

theorem _root_.solution : ∃ K d : ℕ,∀ i : Args,(machine i).cost≤K*(size i+1)^d := by
  apply uniform <;> assumption

end Foundations.SigmaOrRawPlanted
