import Definitions.Def_Foundations_NoncePadTestPacket

set_option maxHeartbeats 1200000
set_option maxRecDepth 2000
open Foundations
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Turing Cslib GlueP GGMHM ElGamalM
open NonceWordFilter (W)
open Foundations.NoncePadTestPacket

theorem solution (C : ℕ) (a m t v : W) (ha : a.length≤C) (hm : m.length≤C) (ht : t.length≤C) (hv : v.length≤C) :
    (NoncePadTestPacket.compare C).run (encodeTuple [a,encodeTuple [m,t,v]])=PMF.pure [decide (a=t)] := by
  exact Foundations.NoncePadTestPacket.compare_law C a m t v ha hm ht hv
