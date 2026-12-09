import Definitions.Def_Foundations_FSHonestProofBudget

open Foundations
open SigabaNeo SigabaNeo.Tape.Prog Cslib ROM FSHonestProofPort FSProverRoutes SigmaProtocol
open MerkleBounds ElGamalM GlueP GGMHM
open Foundations.FSHonestProofBudget

theorem Foundations.FSHonestProofBudget.uniform_cost  : ∃ K d : ℕ,∀ i : FSHonestProofBudget.Input,
    (FSHonestProofPort.machine i.I i.n).cost≤K*(FSHonestProofBudget.size i+1)^d := by
  sorry
