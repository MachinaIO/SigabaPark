import Definitions.Def_Foundations_NoncePadTestPacket

set_option maxHeartbeats 1200000
set_option maxRecDepth 2000
open Foundations
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Turing Cslib GlueP GGMHM ElGamalM
open NonceWordFilter (W)
open Foundations.NoncePadTestPacket

theorem solution (C : ℕ) (m t v : W) (hm : m.length≤C) (ht : t.length≤C) (hv : v.length≤C) :
    (request C).run (encodeTuple [m,t,v])=PMF.pure (v++m) := by
  exact Foundations.NoncePadTestPacket.request_law C m t v hm ht hv
