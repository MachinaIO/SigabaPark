import Definitions.Def_Foundations_NoncePadDuplexWire

set_option maxHeartbeats 1200000
set_option maxRecDepth 2000
open Foundations
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Turing Cslib GlueP GGMHM ElGamalM
open NonceWordFilter (W)
open Foundations.NoncePadDuplexWire

theorem solution (C : ℕ) (a : W) (sign : Bool) (m t v : W)
    (ha : a.length≤C) (hm : m.length≤C) (ht : t.length≤C) (hv : v.length≤C) :
    (post C).run (encodeTuple [a,request sign m t v])=PMF.pure (if sign then a else [decide (a=t)]) := by
  exact Foundations.NoncePadDuplexWire.answer C a sign m t v ha hm ht hv
