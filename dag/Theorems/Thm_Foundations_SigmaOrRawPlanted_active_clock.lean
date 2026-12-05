import Definitions.Def_Foundations_SigmaOrRawPlanted

namespace Foundations.SigmaOrRawPlanted
open SigabaNeo Cslib MerkleBounds SigmaAndABI SigmaOrRawClockRules

theorem active_clock : ∃ K d : ℕ,∀ i : Args,(machine i).cost≤K*(size i+1)^d := by
  sorry

end Foundations.SigmaOrRawPlanted
