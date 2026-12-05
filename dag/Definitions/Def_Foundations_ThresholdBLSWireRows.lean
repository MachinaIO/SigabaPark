import Definitions.Def_Foundations_ThresholdBLSRowTape

/-! The compiled rows implement precisely the public-key and signature maps of the adaptive game. -/
namespace Foundations.ThresholdBLSWireRows
open SigabaNeo Cslib Pairing ThresholdBLSLinear ThresholdBLSEmbedding ThresholdBLSTwistCurve ThresholdBLSRowTape
variable (P : Certified.Params) {I R : Type} [AddCommGroup R] [Module (F P) R] [Fintype R]
local instance : Fact P.val.p.Prime := ⟨(Params.primes_of_check P.property.1).1⟩

theorem public_row (mat : I → ThresholdSpanSharing.Form (F P) R) (u r : R) (i : I) (a : F P) :
    (g2 P).M.run (encodeTuple [bits P (slope P mat u i),P.val.g2 a.val,bits P (offset P mat r i),P.val.encTwist P.val.gen2])=
      PMF.pure (P.val.g2 (mat i (a,r+a • u)).val) := by
  rw [←ThresholdBLSTwistWire.law P mat u r a i]
  let x := a.val • generator P
  have pk : P.val.g2 a.val=P.val.encTwist (raw P x) := by
    change P.val.encTwist (P.val.smul2 _ P.val.gen2)=_
    rw [←raw_generator P,multiple]
  rw [ThresholdBLSTwistWire.commit,pk,ThresholdBLSTwistWire.decode P _ (canonical P x),
    ←raw_generator P,multiple,multiple,addition]
  exact g2_run P _ _ x (generator P)

theorem signing_row (mat : I → ThresholdSpanSharing.Form (F P) R) (u r : R) (i : I) (a h : F P) :
    (g1 P).M.run (encodeTuple [bits P (slope P mat u i),sign P a h,bits P (offset P mat r i),encode P h])=
      PMF.pure (sign P (mat i (a,r+a • u)) h) := by
  unfold sign
  rw [g1_run,row]
  congr 2
  ring

end Foundations.ThresholdBLSWireRows
