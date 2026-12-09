import Definitions.Def_Foundations_FSHonestProofBudget

open Foundations
open SigabaNeo SigabaNeo.Tape.Prog Cslib ROM FSHonestProofPort FSProverRoutes SigmaProtocol
open MerkleBounds ElGamalM GlueP GGMHM
open Foundations.FSHonestProofBudget

theorem solution  : ∃ K d : ℕ,∀ i : FSHonestProofBudget.Input,
    (FSHonestProofPort.machine i.I i.n).cost≤K*(FSHonestProofBudget.size i+1)^d := by
  classical
  exact FSHonestProofBudget.uniform 
