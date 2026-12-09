import Definitions.Def_Foundations_SigmaAdaptiveNominatedCost

namespace Foundations.SigmaAdaptiveNominatedCost
open SigabaNeo Cslib ShamirRoot SigmaAdaptiveNominated MerkleBounds SigmaAdaptiveOnlineCost RSAHashWires RSAHashStages
open SigmaAdaptiveSchedule (Config)

theorem recorded_clock : ∃ K d : ℕ,∀ c : Config,(SigmaAdaptiveNominated.machine c).cost≤K*(size c+1)^d := by
  sorry

end Foundations.SigmaAdaptiveNominatedCost
