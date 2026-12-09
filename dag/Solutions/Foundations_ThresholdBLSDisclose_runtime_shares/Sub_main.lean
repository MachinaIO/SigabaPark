import Definitions.Def_Foundations_ThresholdBLSDisclose

open Foundations
open Foundations.ThresholdBLSDisclose
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Turing Cslib GlueP NumberKit ElGamalM

theorem solution (w : ℕ) (rs : List (Bool × W)) (hw : ∀ r∈rs,r.2.length=w) :
    (machine rs.length (2*w+1)).run (encodeTuple [rs.map Prod.fst,encodeTuple (rs.map Prod.snd)])=
      PMF.pure (encodeTuple (rs.map fun r => if r.1 then r.2 else [])) := by
  apply Foundations.ThresholdBLSDisclose.law <;> assumption
