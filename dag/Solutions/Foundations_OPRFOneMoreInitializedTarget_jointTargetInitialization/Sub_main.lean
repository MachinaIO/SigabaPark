import Definitions.Def_Foundations_OPRFOneMoreInitializedTarget

open Foundations Foundations.OPRFOneMoreInitializedTarget
open SigabaNeo SigabaNeo.Tape.Prog Cslib ROM OPRFOneMoreClient OPRFOneMoreTapeView
open OPRFOneMoreDriverPorts OPRFOneMoreTargetDriver OPRFOneMoreTargetTransactions OPRFOneMoreBankExecution
open OPRFOneMoreNativePorts OPRFOneMorePreload
variable {G : Type} [DecidableEq G]

theorem solution (C : Codec G Word) (R : BLSRecognition.Message C.group) (B m n w ell T : ℕ)
    (A : Machine 3) (x : Word) (U : PMF G) (power : G → G)
    (width : ∀ g,(C.group g).length ≤ w) (cap : bankCap A.time w ≤ B) :
    let O := ROMStatefulDriver.host (plan C R B m n w ell) w (oracle C U power)
    (target C R B m n w ell T A).runWith (oracle C U power) x {} =
      (bank U A.time).bind fun xs =>
        ((OPRFOneMoreTerminalTape.machine A T).runWith (fun q => O (q.1.castSucc,q.2)) x
          (store C [] {} xs,({challenges:=xs,solves:=0} : Ledger G))).map (fun r => (r.1,r.2.2)) := by
  exact Foundations.OPRFOneMoreInitializedTarget.session C R B m n w ell T A x U power width cap
