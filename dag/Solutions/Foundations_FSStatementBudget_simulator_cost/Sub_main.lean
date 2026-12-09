import Definitions.Def_Foundations_FSStatementBudget

open Foundations
open SigabaNeo Cslib SigmaProtocol SigmaVariableRelay SigmaShares MerkleBounds ShamirRoot RSAHashStages RSAHashWires GQCost
open SigabaNeo.Tape.Prog GlueP ElGamalM GGMHM SigmaVariablePacket
open Foundations.FSStatementBudget

theorem solution  : ∃ K d : ℕ, ∀ i : FSStatementBudget.Args,
    (FSStatementSimulator.host (FSStatementSimulator.sample i.J i.pw i.Y i.h) i.N).cost ≤ K*(FSStatementBudget.size i+1)^d := by
  classical
  exact FSStatementBudget.uniform 
