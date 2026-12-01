import Definitions.Def_Foundations_FSRealBudget

open Foundations
open SigabaNeo SigabaNeo.Tape.Prog Cslib ROM SigmaProtocol
open FSSharedBudget (Inputs pw)
open ElGamalM GlueP GGMHM FSSharedRoutes FSSharedDispatcher FSRealExecution
open MerkleBounds Cascade.PacketRoute Cascade.PacketChain Yao.PrepWriter ShamirRoot
open FSUniformPorts FSSharedHonestRoutes FSHonestAdmission
open FSProverRoutes
open Foundations.FSRealBudget

theorem solution  : ∃ K d : ℕ,∀ i : Inputs,
    (ROMStatefulDriver.machine (FSRealExecution.rawPlan (pw i) i.p i.I i.C i.h i.n i.A.time) i.A 0 (state empty)).cost≤K*(size i+1)^d := by
  classical
  exact FSRealBudget.uniform 
