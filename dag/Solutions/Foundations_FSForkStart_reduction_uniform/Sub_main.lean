import Definitions.Def_Foundations_FSForkStart

open Foundations
open SigabaNeo Cslib ROM SigabaNeo.Tape SigabaNeo.Tape.Prog GlueP GGMHM ElGamalM FSChallengeSplice
open Probability Probability.PMF
open Foundations.FSForkStart

theorem solution  (n r ℓ : ℕ) (s : Word) (hs : s.length≤n) :
    (FSForkStart.machine n (r*ℓ)).run (encodeTuple [s])=(PMF.uniformOfFintype (Fin r → BitString ℓ)).bind (fun a =>
      (PMF.uniformOfFintype (Fin r → BitString ℓ)).map (fun b => out s (pack a) (pack b))) := by
  apply FSForkStart.law <;> assumption
