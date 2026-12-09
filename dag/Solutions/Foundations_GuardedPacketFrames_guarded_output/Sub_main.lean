import Definitions.Def_Foundations_GuardedPacketFrames

set_option maxHeartbeats 1200000
set_option maxRecDepth 2000
open Foundations
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing GlueP GGMHM ElGamalM
open Foundations.GuardedPacketFrames

theorem solution (S C : ℕ) (x h : W) (hx : x.length≤C) (hh : h.length≤C) :
    (post S C).run (encodeTuple [x,h])=PMF.pure
      (encodeTuple [NMAC.ComparePhase.request x S,if h=[] then [] else true::h]) := by
  exact Foundations.GuardedPacketFrames.output S C x h hx hh
