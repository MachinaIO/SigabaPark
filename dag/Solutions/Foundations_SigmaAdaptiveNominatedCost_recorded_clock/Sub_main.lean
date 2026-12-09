import Definitions.Def_Foundations_SigmaAdaptiveNominatedCost

namespace Foundations.SigmaAdaptiveNominatedCost
open SigabaNeo Cslib ShamirRoot SigmaAdaptiveNominated MerkleBounds SigmaAdaptiveOnlineCost RSAHashWires RSAHashStages
open SigmaAdaptiveSchedule (Config)

theorem _root_.solution : ∃ K d : ℕ,∀ c : Config,(SigmaAdaptiveNominated.machine c).cost≤K*(size c+1)^d := by
  apply uniform <;> assumption

end Foundations.SigmaAdaptiveNominatedCost
