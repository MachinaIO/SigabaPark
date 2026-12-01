import Definitions.Def_Foundations_OPRFOneMoreTargetTransactions

open Foundations Foundations.OPRFOneMoreTargetTransactions
open SigabaNeo SigabaNeo.Tape.Prog Cslib Turing ROM OPRFOneMoreTapeView OPRFOneMoreTargetDriver
open OPRFOneMoreClient OPRFOneMoreDriverLayout OPRFOneMoreDriverPorts
open OPRFOneMoreBankExecution OPRFOneMoreNativePorts Cascade.PacketChain
variable {G : Type} [DecidableEq G]

theorem solution (C : Codec G Word) (R : BLSRecognition.Message C.group) (B m n w ell : ℕ)
    (U : PMF G) (power : G → G) (width : ∀ v,(C.group v).length ≤ w) (t i u j : Word)
    (N : ℕ) (fits : ∀ (xs : List G),xs.length ≤ N →
      (encodeTuple [encodeTuple [t,i,words C xs,u,j],[]]).length ≤ B ∧
      ∀ v,(encodeTuple [C.group v,encodeTuple [t,i,words C xs,u,j]]).length ≤ B) :
    ∀ k (xs : List G) (l : Ledger G), xs.length+k ≤ N →
      OPRFOneMorePrefetchDriver.calls (ROMStatefulDriver.host (plan C R B m n w ell) w (oracle C U power))
        k (encodeTuple [t,i,words C xs,u,j],l) =
        (OPRFOneMorePreload.bank U k).map fun ys =>
          (encodeTuple [t,i,words C (xs++ys),u,j],OPRFOneMorePreload.pad l ys) := by
  exact Foundations.OPRFOneMoreTargetTransactions.bankPrefix C R B m n w ell U power width t i u j N fits
