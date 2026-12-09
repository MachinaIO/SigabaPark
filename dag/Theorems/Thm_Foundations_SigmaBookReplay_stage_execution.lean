import Definitions.Def_Foundations_SigmaBookReplay

namespace Foundations.SigmaBookReplay
open SigabaNeo Cslib ElGamalM GGMHM GQTape ShamirRoot RSAHashWires RSAHashStages SigmaShares MerkleBounds GQCost

theorem stage_execution (i : Lengths) (bits prior : W) (hb : bits.length=i.coinsBefore)
    (hp : prior.length=i.challengesBefore) :
    (sampler i).M.run (bits++prior)=refreshed i bits prior := by
  sorry

end Foundations.SigmaBookReplay
