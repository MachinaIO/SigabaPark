import Definitions.Def_Foundations_OPRFOneMoreBankScore

open Foundations Foundations.OPRFOneMoreBankScore
open SigabaNeo ROM Cslib OPRFOneMoreClient OPRFOneMoreTapeView OPRFOneMorePreload
open OPRFOneMoreNativePorts OPRFOneMoreBankExecution
variable {G Y : Type}

theorem solution [DecidableEq G] (C : Codec G Y) (U : PMF G) (V : PMF Y) (power : G → G)
    (fallback : G) (L : ℕ) (width : ∀ g,(C.group g).length≤L) (A : Machine 3) (x : Word) :
    let P := compile (replay C A A.time (A.machine.initialConfig x)) {}
    (((OPRFOneMoreBankTape.machine A.time L).runWith (oracle C U power) (unary A.time) {}).bind
      fun r => (target U V power (drain fallback P (tickets C A.time r.1)) r.2).map (targetWin power)) =
      (A.runWith (host C U V power) x ({},0)).map (fun r => sourceWin power r.2) := by
  exact Foundations.OPRFOneMoreBankScore.game C U V power fallback L width A x
