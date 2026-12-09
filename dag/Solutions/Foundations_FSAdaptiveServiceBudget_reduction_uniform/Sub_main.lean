import Definitions.Def_Foundations_FSAdaptiveServiceBudget

open Foundations
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog GlueP ElGamalM GGMHM MerkleBounds
open FSAdaptiveSimService Cascade.PacketRoute Yao.PrepWriter
open Foundations.FSAdaptiveServiceBudget

theorem solution  : ∃ C d : ℕ,∀ (checker prover : Machine) (n : ℕ),
    (FSAdaptiveSimService.machine checker prover n).cost≤C*(checker.cost+prover.cost+n+1)^d := by
  apply FSAdaptiveServiceBudget.uniform <;> assumption
