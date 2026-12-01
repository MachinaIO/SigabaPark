import Definitions.Def_Foundations_OPRFReceiverBudget

open Foundations Foundations.OPRFReceiverArithmetic
open SigabaNeo RSAHashStages RSAHashWires ShamirRoot GQCost MerkleBounds

theorem solution : ∃ K d : ℕ, ∀ w p q, (blind w p).M.cost+(unblind w p q).M.cost ≤ K*(w+1)^d := by
  exact Foundations.OPRFReceiverArithmetic.uniform
