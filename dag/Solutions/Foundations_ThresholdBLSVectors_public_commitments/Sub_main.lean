import Definitions.Def_Foundations_ThresholdBLSVectors

open Foundations
open Foundations.ThresholdBLSVectors
open SigabaNeo Cslib Pairing ThresholdBLSLinear ThresholdBLSEmbedding ThresholdBLSRowTape ThresholdBLSTwistPorts
open PrimeShamirTapeSchemes (pack)
variable (P : Certified.Params) {N : ℕ} {R : Type} [AddCommGroup R] [Module (F P) R] [Fintype R]
variable (mat : Fin N → ThresholdSpanSharing.Form (F P) R)

theorem solution (u r : R) (a : F P) :
    (ThresholdBLSRowBatch.batch P N (pointSize P) (g2 P).M).run (encodeTuple [
      pack (k P) (slope P mat u),P.val.g2 a.val,pack (k P) (offset P mat r),P.val.encTwist P.val.gen2])=
    PMF.pure (encodeTuple (List.ofFn fun i => P.val.g2 (mat i (a,r+a • u)).val)) := by
  apply Foundations.ThresholdBLSVectors.public_vector <;> assumption
