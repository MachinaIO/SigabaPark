import Definitions.Def_Foundations_FSMixedWidthProof

open Foundations
open SigabaNeo SigabaNeo.Tape.Prog Cslib ROM SigmaProtocol FSConversationInstall FSProgrammedOutputTape
open Yao.PrepWriter Cascade.PacketRoute GlueP GGMHM ShamirRoot
open FSStatementSimulator (host limit)
open FiatShamirROMProgramming
open ElGamalM
open Foundations.FSMixedWidthProof

theorem solution  {R : Relation} (p : SigmaProtocol.Params) (I : SigabaNeo.Impl SigmaProtocol.sig) (n N : ℕ) (y : R.Y)
    (hp : (SigmaProtocol.paramsWord R p).length≤n) (hy : (R.encY y).length≤n) (hh : p.chalLen≤n) (s : ROM.State) (hi : (input (SigmaProtocol.paramsWord R p) (R.encY y) s).length≤N) :
    (host (sample (I.machine Alg.simulate) n p.chalLen) N).run (input (SigmaProtocol.paramsWord R p) (R.encY y) s) =
      (simulated p I y s (R.encY y)).map packed := by
  classical
  exact FSMixedWidthProof.law p I n N y hp hy hh s hi
