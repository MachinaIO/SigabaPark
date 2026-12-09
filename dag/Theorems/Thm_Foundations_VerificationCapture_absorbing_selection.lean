import Definitions.Def_Foundations_VerificationCapture

set_option maxHeartbeats 1200000
open Foundations
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing GlueP ElGamalM GGMHM
open VerificationReplay (W)
open Foundations.VerificationCapture

theorem Foundations.VerificationCapture.absorbing_selection (a : List (Bool × W)) (i : ℕ) :
    a.foldl (fun s q => step s q.1 q.2) (.live i)=selected a i := by
  sorry
