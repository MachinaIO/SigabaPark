import Definitions.Def_Foundations_FDHTargetProcessor

open Foundations FDHTargetProcessor
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib ROM
open GGMHM GlueP ElGamalM FDHImageProcessor

/-- The native selective FDH processor bypasses forward evaluation on the planted ROM coordinate and delegates unchanged replies elsewhere. -/
theorem solution (pub : Bool) (m raw q : Word) (B : ℕ) (N : Machine) (hr : raw.length≤B) (hq : q.length≤B) :
    (machine pub m B N).run (encodeTuple [raw,q]) =
      if q=m then PMF.pure (if pub then raw else []) else N.run (encodeTuple [raw,q]) := by
  exact FDHTargetProcessor.law pub m raw q B N hr hq
