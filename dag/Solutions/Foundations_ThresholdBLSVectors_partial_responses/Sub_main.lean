import Definitions.Def_Foundations_ThresholdBLSVectors

open Foundations
open Foundations.ThresholdBLSVectors
open SigabaNeo Cslib Pairing ThresholdBLSLinear ThresholdBLSEmbedding ThresholdBLSRowTape ThresholdBLSTwistPorts
open PrimeShamirTapeSchemes (pack)
variable (P : Certified.Params) {N : ℕ} {R : Type} [AddCommGroup R] [Module (F P) R] [Fintype R]
variable (mat : Fin N → ThresholdSpanSharing.Form (F P) R)

theorem solution (u r : R) (a h : F P) :
    (ThresholdBLSRowBatch.batch P N (g1Width P) (g1 P).M).run (encodeTuple [
      pack (k P) (slope P mat u),sign P a h,pack (k P) (offset P mat r),encode P h])=
    PMF.pure (encodeTuple (List.ofFn fun i => sign P (mat i (a,r+a • u)) h)) := by
  apply Foundations.ThresholdBLSVectors.signing_vector <;> assumption
