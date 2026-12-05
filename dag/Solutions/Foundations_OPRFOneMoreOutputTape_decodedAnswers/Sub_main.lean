import Definitions.Def_Foundations_OPRFOneMoreOutputTape

open Foundations Foundations.OPRFOneMoreOutputTape
open SigabaNeo Cslib Turing ROM OPRFOneMoreClient OPRFOneMoreTapeView
open SigabaNeo.Tape SigabaNeo.Tape.Prog GGMHM GlueP ElGamalM
variable {G Y : Type} [DecidableEq G]

theorem solution (C : Codec G Y) (s : Cache Word G Y) : readOutput C (output C s)=some (pairs s) := by
  exact Foundations.OPRFOneMoreOutputTape.reads C s
