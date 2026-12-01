import Definitions.Def_Foundations_OPRFOneMoreOutputTape

open Foundations Foundations.OPRFOneMoreOutputTape
open SigabaNeo Cslib Turing ROM OPRFOneMoreClient OPRFOneMoreTapeView
open SigabaNeo.Tape SigabaNeo.Tape.Prog GGMHM GlueP ElGamalM
variable {G Y : Type} [DecidableEq G]

theorem Foundations.OPRFOneMoreOutputTape.stableOutput (C : Codec G Y) (s : Cache Word G Y) (cover : Covered s) (x : Word) (v : G) :
    output C (putFirst s x v)=output C s := by
  sorry
