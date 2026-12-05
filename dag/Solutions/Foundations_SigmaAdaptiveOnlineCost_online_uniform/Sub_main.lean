import Definitions.Def_Foundations_SigmaAdaptiveOnlineCost

namespace Foundations.SigmaAdaptiveOnlineCost
open SigabaNeo Cslib ShamirRoot MerkleBounds
open SigmaAdaptiveSchedule (Config)
open SigmaOrRawClockRules

theorem _root_.solution : ∃ K d : ℕ,∀ c : Config,(SigmaAdaptiveOnline.machine c).cost≤K*(size c+1)^d := by
  apply uniform <;> assumption

end Foundations.SigmaAdaptiveOnlineCost
