import Definitions.Def_Foundations_FSAdaptiveConversationBudget

open Foundations
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib GlueP GGMHM ElGamalM
open FSAdaptiveConversationPort Cascade.PacketRoute Yao.PrepWriter MerkleBounds
open Foundations.FSAdaptiveConversationBudget

theorem solution  : ∃ K d : ℕ,∀ (checker transcript : Machine) (n : ℕ),
    let N := n+transcript.time
    let M := procedure transcript N
    (FSAdaptiveSimService.machine checker M (N+M.time)).cost≤K*(checker.cost+transcript.cost+n+1)^d := by
  apply FSAdaptiveConversationBudget.uniform <;> assumption
