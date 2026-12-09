import Definitions.Def_Foundations_ParallelLivePacket

set_option maxHeartbeats 1200000
set_option maxRecDepth 2000
open Foundations
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing GlueP GGMHM ElGamalM EtMR
open Foundations.ParallelLivePacket

theorem solution (M : Machine) (S C : ℕ) (q l x : W) (hq : q.length≤C) (hl : l.length≤C)
    (he : M.run (q++l.tail)=PMF.pure x) :
    (packet M S C).run (encodeTuple [q,l])=PMF.pure (encodeTuple [NMAC.ComparePhase.request x S,l]) := by
  exact Foundations.ParallelLivePacket.law M S C q l x hq hl he
