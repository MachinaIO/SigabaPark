import Definitions.Def_Foundations_SigmaOrRawInstall

namespace Foundations.SigmaOrRawInstall
open SigabaNeo Cslib MerkleBounds ShamirRoot SigmaActiveFive
open SigmaOrRawClockRules

theorem _root_.solution : ∃ K d : ℕ,∀ i : Config,(compiled i).cost≤K*(size i+1)^d := by
  apply uniform <;> assumption

end Foundations.SigmaOrRawInstall
