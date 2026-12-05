import Definitions.Def_Foundations_SigmaReplayCost

open SigabaNeo Cslib Turing MultiTapeMachine Foundations Foundations.SigmaMachineRewind
open Foundations.SigmaReplayCost Foundations.SigmaReplayLoop

/-- Scheduler uniform for the compiled machine. -/
theorem Foundations.SigmaReplayCost.scheduler_uniform : ∃ C d : ℕ, ∀ p : Params, (machine p.B p.j p.a p.K p.R).cost ≤ C*(size p+1)^d := by
  sorry
