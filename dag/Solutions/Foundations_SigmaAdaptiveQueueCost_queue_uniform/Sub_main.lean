import Definitions.Def_Foundations_SigmaAdaptiveQueueCost

namespace Foundations.SigmaAdaptiveQueueCost
open SigabaNeo Cslib SigmaAdaptiveQueue MerkleBounds GQCost GQTape ShamirRoot RSAHashStages RSAHashWires

theorem _root_.solution : ∃ C d : ℕ,∀ i : Config,(driver i).cost≤C*(size i+1)^d := by
  apply uniform <;> assumption

end Foundations.SigmaAdaptiveQueueCost
