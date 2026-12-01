import Definitions.Def_Foundations_ThresholdBLSRowBatch

/-! Complete public-key and signing vector tapes accept packed runtime slope and mask vectors. -/
namespace Foundations.ThresholdBLSVectors
open SigabaNeo Cslib Pairing ThresholdBLSLinear ThresholdBLSEmbedding ThresholdBLSRowTape ThresholdBLSTwistPorts
open PrimeShamirTapeSchemes (pack)
variable (P : Certified.Params) {N : ℕ} {R : Type} [AddCommGroup R] [Module (F P) R] [Fintype R]
variable (mat : Fin N → ThresholdSpanSharing.Form (F P) R)

theorem public_vector (u r : R) (a : F P) :
    (ThresholdBLSRowBatch.batch P N (pointSize P) (g2 P).M).run (encodeTuple [
      pack (k P) (slope P mat u),P.val.g2 a.val,pack (k P) (offset P mat r),P.val.encTwist P.val.gen2])=
    PMF.pure (encodeTuple (List.ofFn fun i => P.val.g2 (mat i (a,r+a • u)).val)) :=
  ThresholdBLSRowBatch.run P N _ _ _ _ _ _ _ (point_len ..) (point_len ..) (fun _ => point_len ..)
    (fun i => ThresholdBLSWireRows.public_row P mat u r i a)

theorem signing_vector (u r : R) (a h : F P) :
    (ThresholdBLSRowBatch.batch P N (g1Width P) (g1 P).M).run (encodeTuple [
      pack (k P) (slope P mat u),sign P a h,pack (k P) (offset P mat r),encode P h])=
    PMF.pure (encodeTuple (List.ofFn fun i => sign P (mat i (a,r+a • u)) h)) :=
  ThresholdBLSRowBatch.run P N _ _ _ _ _ _ _ (g1_len ..) (g1_len ..) (fun _ => g1_len ..)
    (fun i => ThresholdBLSWireRows.signing_row P mat u r i a h)

end Foundations.ThresholdBLSVectors
