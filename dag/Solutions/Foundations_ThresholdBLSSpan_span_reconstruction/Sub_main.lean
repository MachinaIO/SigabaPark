import Definitions.Def_Foundations_ThresholdBLSSpan

open Foundations
open Foundations.ThresholdBLSSpan
open SigabaNeo Pairing ThresholdBLSLinear
variable (P : Certified.Params)
variable {I S R : Type} [Fintype I] [DecidableEq I] [DecidableEq S]
variable [AddCommGroup R] [Module (F P) R]

theorem solution [Fintype R] (owner : I → S) (M : Matrix P (I:=I) (R:=R)) (J : Finset S)
    (qualified : ThresholdSpanSharing.accepts M (rows owner J)) :
    ∃ w : rows owner J → F P, ∀ x r h ss,
      let a := shares P M x r
      let faults := bad P owner J (fun i => P.val.g2 (a i).val) h ss
      combine P owner J (fun i => P.val.g2 (a i).val) h ss w =
        if faults.Nonempty then .inl faults else .inr (sign P x h) := by
  apply Foundations.ThresholdBLSSpan.authorized <;> assumption
