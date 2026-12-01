import Definitions.Def_Foundations_SigmaAdaptiveProbeCost

namespace Foundations.SigmaAdaptiveProbeCost
open SigabaNeo Cslib IDCompiledCost MerkleBounds SigmaAdaptiveProbe ShamirRoot

theorem _root_.solution : ∃ K d : ℕ,∀ i : Arg,(SigmaAdaptiveProbe.machine i).cost≤K*(size i+1)^d := by
  apply uniform <;> assumption

end Foundations.SigmaAdaptiveProbeCost
