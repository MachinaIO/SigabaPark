import Definitions.Def_Foundations_SigmaOrRawInstall

namespace Foundations.SigmaOrRawInstall
open SigabaNeo Cslib MerkleBounds ShamirRoot SigmaActiveFive
open SigmaOrRawClockRules

theorem whole_clock : ∃ K d : ℕ,∀ i : Config,(compiled i).cost≤K*(size i+1)^d := by
  sorry

end Foundations.SigmaOrRawInstall
