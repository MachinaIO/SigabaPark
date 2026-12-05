import Definitions.Def_Foundations_SigmaParsedReplayCost

namespace Foundations.SigmaParsedReplayCost
open SigabaNeo Cslib ShamirRoot MerkleBounds RSAHashStages RSAHashWires SigmaAdaptiveOnlineCost
open SigmaAdaptiveSchedule (Config)
open SigmaParsedReplay
open SigmaOrRawClockRules

theorem _root_.solution : ∃ K d : ℕ,∀ c : Config,(machine c).cost≤K*(size c+1)^d := by
  apply Foundations.SigmaParsedReplayCost.uniform <;> assumption

end Foundations.SigmaParsedReplayCost
