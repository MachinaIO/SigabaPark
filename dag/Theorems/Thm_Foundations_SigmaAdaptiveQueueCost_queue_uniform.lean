import Definitions.Def_Foundations_SigmaAdaptiveQueueCost

namespace Foundations.SigmaAdaptiveQueueCost
open SigabaNeo Cslib SigmaAdaptiveQueue MerkleBounds GQCost GQTape ShamirRoot RSAHashStages RSAHashWires

theorem queue_uniform : ∃ C d : ℕ,∀ i : Config,(driver i).cost≤C*(size i+1)^d := by
  sorry

end Foundations.SigmaAdaptiveQueueCost
