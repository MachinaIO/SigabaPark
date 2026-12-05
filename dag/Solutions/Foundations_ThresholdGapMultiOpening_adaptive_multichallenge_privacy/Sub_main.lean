import Definitions.Def_Foundations_ThresholdGapMultiOpening

open Foundations
open Foundations.ThresholdGapMultiOpening
open Cslib.Crypto.Protocols.SecretSharing Cslib.Probability.PMF
variable {I Y : Type} [DecidableEq I]
variable {N D q : ℕ} [Fact q.Prime]
open Foundations.ThresholdGapMultiOpening

theorem solution (p : Shamir.Params (ZMod q) (Fin N)) (a b : Fin D → ZMod q)
    (next : Log (Fin D × Fin N) (ZMod q) → Fin D × Fin N) (r : ℕ) :
    game p a next r = game p b next r := by
  apply Foundations.ThresholdGapMultiOpening.privacy (p:=p) (a:=a) (b:=b) (next:=next) (r:=r) <;> assumption
