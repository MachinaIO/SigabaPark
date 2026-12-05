import Definitions.Def_Foundations_OPRFOneMoreStateDriver

open Foundations Foundations.OPRFOneMoreStateDriver
open SigabaNeo Cslib Turing MultiTapeMachine ROM OPRFOneMoreClient OPRFOneMoreTapeView
open OPRFOneMorePreload OPRFOneMoreBankScore OPRFOneMoreNativePorts
variable {G Y : Type} [DecidableEq G]

theorem solution (C : Codec G Y) (U : PMF G) (V : PMF Y) (power : G → G) (fallback : G)
    (L : ℕ) (width : ∀ g,(C.group g).length≤L) (A : Machine 3) (x : Word) :
    (((OPRFOneMoreBankTape.machine A.time L).runWith (oracle C U power) (unary A.time) {}).bind
      fun r => (A.runWith (host C V power fallback) x ({},tickets C A.time r.1,r.2)).map (fun z => targetWin power (finish z.2))) =
      (A.runWith (OPRFOneMoreTapeView.host C U V power) x ({},0)).map (fun r => sourceWin power r.2) := by
  exact Foundations.OPRFOneMoreStateDriver.win C U V power fallback L width A x
