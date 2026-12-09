import Definitions.Def_Foundations_ThresholdBLSVictimPrefix

open Foundations
open Foundations.ThresholdBLSVictimPrefix
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Turing Cslib GlueP NumberKit ElGamalM

theorem Foundations.ThresholdBLSVictimPrefix.runtime_roster (n w : ℕ) (bs x data : W) (hx : x.length=w) (hb : bs.length≤n) (hd : data.length≤n*w) :
    (machine n w).run (encodeTuple [bs,x,data])=PMF.pure (result w x bs data) := by
  sorry
