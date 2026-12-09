import Definitions.Def_Foundations_FSSimPacket

open Foundations
open SigabaNeo Cslib Turing SigabaNeo.Tape SigabaNeo.Tape.Prog ROM ElGamalM GlueP GGMHM
open SigmaProtocol FSSignatureReplay
open Foundations.FSSimPacket

theorem solution  {R : Relation} (p : SigmaProtocol.Params) (I : SigabaNeo.Impl SigmaProtocol.sig) (y : R.Y) (n : ℕ)
    (hw : (SigmaProtocol.paramsWord R p).length≤n) (hy : (R.encY y).length≤n) (hl : p.chalLen≤n) :
    ((sampler (I.machine Alg.simulate) n p.chalLen).run (encodeTuple [SigmaProtocol.paramsWord R p,R.encY y])).map (read p) =
      FSForgeExtraction.simSource p I y := by
  apply FSSimPacket.law <;> assumption
