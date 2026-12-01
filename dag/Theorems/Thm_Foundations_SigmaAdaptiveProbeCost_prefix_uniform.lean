import Definitions.Def_Foundations_SigmaAdaptiveProbeCost

namespace Foundations.SigmaAdaptiveProbeCost
open SigabaNeo Cslib IDCompiledCost MerkleBounds SigmaAdaptiveProbe ShamirRoot

theorem prefix_uniform : ∃ K d : ℕ,∀ i : Arg,(SigmaAdaptiveProbe.machine i).cost≤K*(size i+1)^d := by
  sorry

end Foundations.SigmaAdaptiveProbeCost
