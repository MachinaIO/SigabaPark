import Definitions.Def_Foundations_ThresholdBLSRobust

open Foundations
open Foundations.ThresholdBLSRobust
open SigabaNeo Cslib Pairing ThresholdBLSLinear ThresholdBLSSpan
open Cslib.Crypto.Protocols.SecretSharing
variable (P : Certified.Params) {I S R : Type} [Fintype I] [DecidableEq I] [DecidableEq S]
variable [AddCommGroup R] [Module (F P) R] [Fintype R]

theorem solution (owner : I → S) (mat : I → ThresholdSpanSharing.Form (F P) R) (J : Finset S)
    (qualified : ThresholdSpanSharing.accepts mat (rows owner J)) :
    ∃ w : rows owner J → F P,∀ x r h ss,
    let pk := fun i => P.val.g2 (mat i (x,r)).val
    (∀ faults,combine P owner J pk h ss w=.inl faults →
      ∀ j∈faults,∃ i,owner i=j ∧ ss i≠sign P (mat i (x,r)) h) ∧
    (∀ s,combine P owner J pk h ss w=.inr s → verify P (P.val.g2 x.val) h s) := by
  apply Foundations.ThresholdBLSRobust.consistent <;> assumption
