import Definitions.Def_Foundations_OPRFReceiverBudget

open Foundations Foundations.OPRFReceiverArithmetic
open SigabaNeo RSAHashStages RSAHashWires ShamirRoot GQCost MerkleBounds

theorem Foundations.OPRFReceiverArithmetic.phases_uniform : ∃ K d : ℕ, ∀ w p q, (blind w p).M.cost+(unblind w p q).M.cost ≤ K*(w+1)^d := by
  sorry
