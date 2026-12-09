import Definitions.Def_Foundations_OkamotoCheckedClock

namespace Foundations.OkamotoCheckedClock
open SigabaNeo DLog ShamirRoot MerkleBounds SigmaShares IDHostCircuit
open OkamotoCheckedSource SigmaOrRawClockRules
open SigmaOrRawFields (domain)

theorem _root_.solution : ∃ K d : ℕ,∀ x : Args,(machine x).cost≤K*(size x+1)^d := by
  apply Foundations.OkamotoCheckedClock.uniform <;> assumption

end Foundations.OkamotoCheckedClock
