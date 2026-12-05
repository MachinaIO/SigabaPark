import Definitions.Def_Foundations_GQMachineRewind

open SigabaNeo Cslib Turing MultiTapeMachine Foundations Foundations.SigmaMachineRewind
open Foundations.GQMachineRewind

/-- Actual replay on a binary RSA challenge followed by checked two-packet GQ extraction. -/
theorem solution : ∃ K d : ℕ, ∀ k m (N : MultiTapePTM k Bool (Fin m)) stop T w n e,
    (attack N stop T (finish w n e)).cost ≤ K*((Machine.ofPTM N T).cost+w+e.size+1)^d := by
  exact Foundations.GQMachineRewind.uniform
