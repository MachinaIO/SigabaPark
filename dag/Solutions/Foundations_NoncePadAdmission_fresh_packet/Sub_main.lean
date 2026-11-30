import Definitions.Def_Foundations_NoncePadAdmission

set_option maxHeartbeats 1200000
open Foundations
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing GlueP ElGamalM GGMHM
open Foundations.NoncePadAdmission

theorem solution (C T : ℕ) (m v : W) (xs : List W) (hm : m.length≤C) (hv : v.length≤C)
    (hl : (encodeTuple xs).length≤C) (count : xs.length≤T) (each : ∀ x ∈ xs,x.length≤C) :
    (machine C T).cost≤KM*(6*C+3+3*(8*(C+1)+2)+(route C T).pcount+2)^2 ∧
    (machine C T).run (encodeTuple [m,v,encodeTuple xs])=
      PMF.pure (if v∈xs then [] else encodeTuple [v++m,encodeTuple (v::xs)]) := by
  exact Foundations.NoncePadAdmission.law C T m v xs hm hv hl count each
