import Definitions.Def_Foundations_SigmaBookReplay

namespace Foundations.SigmaBookReplay
open SigabaNeo Cslib ElGamalM GGMHM GQTape ShamirRoot RSAHashWires RSAHashStages SigmaShares MerkleBounds GQCost

theorem _root_.solution : ∃ K d : ℕ,∀ i,(sampler i).M.cost≤K*(size i+1)^d := by
  apply uniform <;> assumption

end Foundations.SigmaBookReplay
