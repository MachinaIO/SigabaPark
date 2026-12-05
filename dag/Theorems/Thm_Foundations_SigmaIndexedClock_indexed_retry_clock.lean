import Definitions.Def_Foundations_SigmaIndexedClock

namespace Foundations.SigmaIndexedClock
open SigabaNeo ShamirRoot MerkleBounds RSAHashStages RSAHashWires
open SigmaAdaptiveSchedule (Config)
open SigmaIndexedRows SigmaOrRawClockRules

theorem indexed_retry_clock : ∃ K d : ℕ,∀ (c : Config) (r : ℕ),(SigmaIndexedReplay.machine c r).cost≤K*(size (c,r)+1)^d := by
  apply Foundations.SigmaIndexedClock.uniform <;> assumption

end Foundations.SigmaIndexedClock
