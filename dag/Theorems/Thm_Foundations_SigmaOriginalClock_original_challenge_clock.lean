import Definitions.Def_Foundations_SigmaOriginalClock

namespace Foundations.SigmaOriginalClock
open SigabaNeo ShamirRoot MerkleBounds RSAHashStages RSAHashWires
open SigmaAdaptiveSchedule (Config)
open SigmaOriginalRows SigmaOrRawClockRules

theorem original_challenge_clock : ∃ K d : ℕ,∀ (c : Config) (r : ℕ),(SigmaOriginalReplay.machine c r).cost≤K*(size (c,r)+1)^d := by
  sorry

end Foundations.SigmaOriginalClock
