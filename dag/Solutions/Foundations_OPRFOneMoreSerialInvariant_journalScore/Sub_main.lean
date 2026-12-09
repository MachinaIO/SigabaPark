import Definitions.Def_Foundations_OPRFOneMoreSerialInvariant

open Foundations Foundations.OPRFOneMoreSerialInvariant
open SigabaNeo Cslib ROM OPRFOneMoreClient OPRFOneMoreTapeView OPRFOneMoreHashTransaction
open OPRFOneMoreFirstCache OPRFOneMoreOutputTape
variable {G : Type} [DecidableEq G]

theorem solution (C : Codec G Word) (power : G → G) (T : Table) (s : Cache Word G Word)
    (xs : List G) (l : Ledger G) (v : Valid C T s xs l) :
    bit C power (output C s) l = sourceWin power (s,l.solves) := by
  exact Foundations.OPRFOneMoreSerialInvariant.terminal C power T s xs l v
