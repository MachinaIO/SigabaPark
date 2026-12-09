import Definitions.Def_Foundations_FSSharedBudget

open Foundations
open SigabaNeo SigabaNeo.Tape.Prog Cslib ROM SigmaProtocol
open ElGamalM GlueP GGMHM FSSharedRoutes FSSharedDispatcher FSSharedExecution
open MerkleBounds Cascade.PacketRoute Cascade.PacketChain Yao.PrepWriter ShamirRoot
open FSMixedWidthProof
open FSUniformPorts
open Foundations.FSSharedBudget

theorem solution  : ∃ K d : ℕ,∀ i : Inputs, (ROMStatefulDriver.machine (FSSharedExecution.rawPlan (pw i) i.p i.I i.C i.h i.n i.A.time) i.A 0 (state empty)).cost≤K*(size i+1)^d := by
  classical
  exact FSSharedBudget.uniform 
