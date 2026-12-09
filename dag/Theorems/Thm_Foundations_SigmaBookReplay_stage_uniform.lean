import Definitions.Def_Foundations_SigmaBookReplay

namespace Foundations.SigmaBookReplay
open SigabaNeo Cslib ElGamalM GGMHM GQTape ShamirRoot RSAHashWires RSAHashStages SigmaShares MerkleBounds GQCost

theorem stage_uniform : ∃ K d : ℕ,∀ i,(sampler i).M.cost≤K*(size i+1)^d := by
  sorry

end Foundations.SigmaBookReplay
