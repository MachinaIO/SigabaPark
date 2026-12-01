import Definitions.Def_Foundations_SigmaIndexedClock

namespace Foundations.SigmaIndexedClock
open SigabaNeo ShamirRoot MerkleBounds RSAHashStages RSAHashWires
open SigmaAdaptiveSchedule (Config)
open SigmaIndexedRows SigmaOrRawClockRules

theorem _root_.solution : ∃ K d : ℕ,∀ (c : Config) (r : ℕ),(SigmaIndexedReplay.machine c r).cost≤K*(size (c,r)+1)^d := by
  apply Foundations.SigmaIndexedClock.uniform <;> assumption

end Foundations.SigmaIndexedClock
