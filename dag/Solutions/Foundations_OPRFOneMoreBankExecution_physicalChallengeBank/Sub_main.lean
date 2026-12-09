import Definitions.Def_Foundations_OPRFOneMoreBankExecution

open Foundations Foundations.OPRFOneMoreBankExecution
open SigabaNeo Cslib Turing MultiTapeMachine ROM OPRFOneMorePreload OPRFOneMoreBankTape
open OPRFOneMoreNativePorts OPRFOneMoreClient
open OPRFOneMoreTapeView (Codec)
variable {G Y : Type}

theorem solution (C : Codec G Y) (U : PMF G) (power : G → G) (L n : ℕ) (width : ∀ g,(C.group g).length≤L)
    (l : Ledger G) :
    (machine n L).runWith (oracle C U power) (unary n) l =
      (bank U n).map fun xs => (words C xs,pad l xs) := by
  exact Foundations.OPRFOneMoreBankExecution.joint C U power L n width l
