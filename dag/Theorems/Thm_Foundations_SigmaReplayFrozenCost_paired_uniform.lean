import Definitions.Def_Foundations_SigmaReplayFrozenCost

open Foundations Foundations.SigmaReplayFrozenCost
open SigabaNeo Cslib GQTape ShamirRoot RSAHashWires RSAHashStages MerkleBounds GQCost SigmaReplayFrozen

theorem Foundations.SigmaReplayFrozenCost.paired_uniform :
∃ K d : ℕ,∀ p : Params,(stage p.g p.n p.u p.h p.r p.w p.Q p.E).M.cost≤K*(size p+1)^d := by
  sorry
