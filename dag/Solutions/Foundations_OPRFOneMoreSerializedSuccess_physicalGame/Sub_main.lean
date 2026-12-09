import Definitions.Def_Foundations_OPRFOneMoreSerializedSuccess

open Foundations Foundations.OPRFOneMoreSerializedSuccess
open SigabaNeo Cslib ROM OPRFOneMoreClient OPRFOneMoreTapeView OPRFOneMoreTargetDriver
open OPRFOneMoreSerialSpace OPRFOneMoreSerialCoupling OPRFOneMoreCacheCapacity
open OPRFOneMorePreload OPRFOneMoreNativePorts OPRFOneMoreBankExecution OPRFOneMoreBankScore OPRFOneMoreOutputTape
variable {G : Type} [DecidableEq G]

theorem solution (C : Codec G Word) (R : BLSRecognition.Message C.group) (U : PMF G)
    (power : G → G) (fallback : G) (K w ell : ℕ) (A : Machine 3) (x : Word)
    (width : ∀ v,(C.group v).length=w) (hw : w≤K) (he : ell≤K) (ha : A.time≤K) (digest : ∀ y,C.digest y=y) :
    ((target C R (capacity K) K (limit K) w ell (copySize C R K w ell) A).runWith (oracle C U power) x {}).map
      (fun r => OPRFOneMoreSerialInvariant.bit C power r.1 r.2) =
    (A.runWith (OPRFOneMoreTapeView.host C U (uniformWord ell) power) x ({},0)).map (fun r => sourceWin power r.2) := by
  exact Foundations.OPRFOneMoreSerializedSuccess.success C R U power fallback K w ell A x width hw he ha digest
