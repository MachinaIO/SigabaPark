import Definitions.Def_Foundations_SigmaOrSessionWriteCost

namespace Foundations.SigmaOrSessionWriteCost
open SigabaNeo SigmaOrSessionWrite GQCost GQTape MerkleBounds ShamirRoot RSAHashWires RSAHashStages SigmaShares

theorem write_uniform : ∃ K d : ℕ,∀ i : Args,
    (opening i.M i.rq i.left i.right i.t i.s).M.cost+(closing i.M i.rq i.left i.right i.t).M.cost≤K*(size i+1)^d := by
  sorry

end Foundations.SigmaOrSessionWriteCost
