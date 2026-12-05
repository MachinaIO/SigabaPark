import Definitions.Def_Foundations_OPRFOneMoreTargetTransactions

open Foundations Foundations.OPRFOneMoreTargetTransactions
open SigabaNeo SigabaNeo.Tape.Prog Cslib Turing ROM OPRFOneMoreTapeView OPRFOneMoreTargetDriver
open OPRFOneMoreClient OPRFOneMoreDriverLayout OPRFOneMoreDriverPorts
open OPRFOneMoreBankExecution OPRFOneMoreNativePorts Cascade.PacketChain
variable {G : Type} [DecidableEq G]

theorem solution (C : Codec G Word) (R : BLSRecognition.Message C.group) (B m n w ell : ℕ)
    (U : PMF G) (power : G → G) (width : ∀ v,(C.group v).length ≤ w)
    (q st : Word) (l : Ledger G) (h : (encodeTuple [st,q]).length ≤ B)
    (fits : ∀ a,a.length ≤ w → (encodeTuple [a,st]).length ≤ B) :
    ROMStatefulDriver.host (plan C R B m n w ell) w (oracle C U power) (2,q) (st,l) =
      (oracle C U power (1,q) l).map fun z => (z.1,st,z.2) := by
  exact Foundations.OPRFOneMoreTargetTransactions.solveStep C R B m n w ell U power width q st l h fits
