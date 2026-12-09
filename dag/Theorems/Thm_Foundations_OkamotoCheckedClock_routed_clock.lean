import Definitions.Def_Foundations_OkamotoCheckedClock

namespace Foundations.OkamotoCheckedClock
open SigabaNeo DLog ShamirRoot MerkleBounds SigmaShares IDHostCircuit
open OkamotoCheckedSource SigmaOrRawClockRules
open SigmaOrRawFields (domain)

theorem routed_clock : ∃ K d : ℕ,∀ x : Args,(machine x).cost≤K*(size x+1)^d := by
  sorry

end Foundations.OkamotoCheckedClock
