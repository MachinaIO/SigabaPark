import Definitions.Def_Foundations_FSSharedHonest

open Foundations
open SigabaNeo Cslib ROM SigmaProtocol FiatShamirROMProgramming
open SigabaNeo.Tape.Prog Cascade.PacketRoute Cascade.PacketChain ShamirRoot
open FSSharedRoutes FSSharedHonestRoutes FSSharedDispatcher FSHonestProofPort
open Foundations.FSSharedHonest

theorem solution  {R : Relation} (p : SigmaProtocol.Params) (I : SigabaNeo.Impl SigmaProtocol.sig)
    (h : ROM.Params) (m n B : ℕ) (x : R.X) (y : R.Y) (s : ROM.State) (cm : (I.machine Alg.commit).time≤n)
    (rs : (I.machine Alg.respond).time≤n) (hp : (SigmaProtocol.paramsWord R p).length≤n)
    (hx : (R.encX x).length≤n) (hy : (R.encY y).length≤n) (hh : h.outLen≤n)
    (sz : ROMHashImpl.Sized h s) (rows : s.table.length≤m)
    (fit : (encodeTuple [encoded (SigmaProtocol.paramsWord R p) (R.encX x) (R.encY y),state s]).length≤B) :
    (machine (I.machine Alg.commit) (I.machine Alg.respond) h m n B).M.run
      (encodeTuple [encoded (SigmaProtocol.paramsWord R p) (R.encX x) (R.encY y),state s])=
      (FiatShamirROMProgramming.real p I h x y s (R.encY y)).map view := by
  classical
  exact FSSharedHonest.law p I h m n B x y s cm rs hp hx hy hh sz rows fit
