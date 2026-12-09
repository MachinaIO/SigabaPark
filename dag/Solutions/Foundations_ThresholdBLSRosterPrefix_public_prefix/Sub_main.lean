import Definitions.Def_Foundations_ThresholdBLSRosterPrefix

open Foundations
open Foundations.ThresholdBLSRosterPrefix
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Turing Cslib GlueP NumberKit ElGamalM

theorem solution (n w : ℕ) (bs data : W) (hb : bs.length≤n) (hd : data.length≤n*w) :
    (machine n w).run (encodeTuple [bs,data])=PMF.pure (data.take (bs.length*w)) := by
  apply Foundations.ThresholdBLSRosterPrefix.law <;> assumption
