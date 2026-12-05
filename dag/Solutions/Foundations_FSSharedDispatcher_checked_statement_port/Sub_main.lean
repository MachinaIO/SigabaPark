import Definitions.Def_Foundations_FSSharedDispatcher

open Foundations
open SigabaNeo Cslib ROM SigmaProtocol FiatShamirROMProgramming
open Cascade.PacketRoute Cascade.PacketChain ShamirRoot FSSharedRoutes
open Foundations.FSSharedDispatcher

theorem solution  {R : Relation} (p : SigmaProtocol.Params) (I : SigabaNeo.Impl SigmaProtocol.sig)
    (C : Machine) (n B T : ℕ) (hc : Admission R C T) (q : Word) (s : ROM.State)
    (time : C.time≤n) (hq : q.length≤T) (pw : (SigmaProtocol.paramsWord R p).length≤n) (hh : p.chalLen≤n)
    (fit : (encodeTuple [state s,q]).length≤B) :
    (proofPort (SigmaProtocol.paramsWord R p) C (FSMixedWidthProof.sample (I.machine Alg.simulate) n p.chalLen) B).M.run
      (encodeTuple [state s,q])=(handler R p I ⟨0,0⟩ true (0,q) s).map view := by
  classical
  exact FSSharedDispatcher.proof_law p I C n B T hc q s time hq pw hh fit
