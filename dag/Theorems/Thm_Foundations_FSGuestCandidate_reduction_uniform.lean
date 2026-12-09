import Definitions.Def_Foundations_FSGuestCandidate

open Foundations
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing MultiTapeTM GlueP ElGamalM GGMHM ROM
open Foundations.FSGuestCandidate

theorem Foundations.FSGuestCandidate.reduction_uniform  (n : ℕ) (w : Word) (fit : w.length≤n) :
    (FSGuestCandidate.machine n).run w=PMF.pure (emit (FiatShamirROMSound.candidate w)) := by sorry
