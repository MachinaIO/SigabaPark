import Definitions.Def_Foundations_VerificationCapture

set_option maxHeartbeats 1200000
open Foundations
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing GlueP ElGamalM GGMHM
open VerificationReplay (W)
open Foundations.VerificationCapture

theorem solution (C : ℕ) (v : Cursor) (sign : Bool) (w : W) (hv : (wire v).length≤C) (hw : w.length≤C) :
    (machine C).cost≤KM*(6*C+7+3*(8*(C+2)+2)+(transition C).pcount+2)^2 ∧
    (machine C).run (encodeTuple [wire v,[sign],w])=PMF.pure (wire (step v sign w)) := by
  exact Foundations.VerificationCapture.law C v sign w hv hw
