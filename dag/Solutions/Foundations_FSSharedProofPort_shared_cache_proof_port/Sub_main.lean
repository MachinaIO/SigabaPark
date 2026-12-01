import Definitions.Def_Foundations_FSSharedProofPort

open Foundations
open SigabaNeo Cslib ROM SigmaProtocol FiatShamirROMProgramming
open SigabaNeo.Tape.Prog GlueP GGMHM Yao.PrepWriter Cascade.PacketRoute ShamirRoot
open FSStatementSimulator (limit)
open ElGamalM
open Foundations.FSSharedProofPort

theorem solution  {R : Relation} (p : SigmaProtocol.Params) (I : SigabaNeo.Impl SigmaProtocol.sig) (n N : ℕ) (y : R.Y)
    (hp : (SigmaProtocol.paramsWord R p).length≤n) (hy : (R.encY y).length≤n) (hh : p.chalLen≤n) (s : ROM.State) (hi : (input (SigmaProtocol.paramsWord R p) (R.encY y) s).length≤N) :
    (host (FSMixedWidthProof.sample (I.machine Alg.simulate) n p.chalLen) N).run (input (SigmaProtocol.paramsWord R p) (R.encY y) s) =
      (simulated p I y s (R.encY y)).map (fun r => FSLoggedHashPort.packet r.1 r.2) := by
  classical
  exact FSSharedProofPort.law p I n N y hp hy hh s hi
