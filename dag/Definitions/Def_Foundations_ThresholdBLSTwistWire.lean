import Definitions.Def_Foundations_ThresholdBLSTwistGenerator
import Definitions.Def_Foundations_ThresholdBLSPublic

/-! Decode the ordinary challenger's bare G2 key, then form the setup commitments without its exponent. -/
namespace Foundations.ThresholdBLSTwistWire
open SigabaNeo SigabaNeo.Lattices.Algo Pairing ThresholdBLSLinear ThresholdBLSTwistCurve
open ThresholdBLSEmbedding
variable (P : Certified.Params)
local instance : Fact P.val.p.Prime := ⟨(Params.primes_of_check P.property.1).1⟩
def read2 (w : W) : F2 := (val (w.take P.val.curve.width),val (w.drop P.val.curve.width))
def read : W → TwistPoint
  | true :: w => some (read2 P (w.take (2*P.val.curve.width)),read2 P (w.drop (2*P.val.curve.width)))
  | _ => none

theorem element (x : F2) (hx : BLSKeyEncoding.good P x) : read2 P (P.val.enc2 x)=x := by
  obtain ⟨a,b⟩ := x
  have w (x : ℕ) (h : x<P.val.p) : x<2^P.val.curve.width := h.trans Nat.lt_log2_self
  unfold read2 Params.enc2
  simp only [DHM.bitsLE_eq_toBits]
  have ht := List.take_append_length (l₁:=toBits P.val.curve.width a) (l₂:=toBits P.val.curve.width b)
  have hd := List.drop_append_length (l₁:=toBits P.val.curve.width a) (l₂:=toBits P.val.curve.width b)
  rw [length_toBits] at ht hd
  rw [ht,hd,ModArith.toBits_lt_val (w _ hx.1),ModArith.toBits_lt_val (w _ hx.2)]

theorem decode (U : TwistPoint) (h : BLSKeyEncoding.canonical P U) : read P (P.val.encTwist U)=U := by
  cases U with
  | none => rfl
  | some v =>
    obtain ⟨x,y⟩ := v
    have len : (P.val.enc2 x).length=2*P.val.curve.width := by simp [Params.enc2,DLog.bitsLE];omega
    have ht := List.take_append_length (l₁:=P.val.enc2 x) (l₂:=P.val.enc2 y)
    have hd := List.drop_append_length (l₁:=P.val.enc2 x) (l₂:=P.val.enc2 y)
    rw [len] at ht hd
    simp only [Params.encTwist,read,ht,hd,element P x h.1,element P y h.2]

variable {I R : Type} [AddCommGroup R] [Module (F P) R] [Fintype R]
def commit (mat : I → ThresholdSpanSharing.Form (F P) R) (pk : W) (u r : R) (j : I) :=
  P.val.encTwist (P.val.add2 (P.val.smul2 (slope P mat u j).val (read P pk))
    (P.val.smul2 (offset P mat r j).val P.val.gen2))

theorem law (mat : I → ThresholdSpanSharing.Form (F P) R) (u r : R) (a : F P) (j : I) :
    commit P mat (P.val.g2 a.val) u r j=P.val.g2 (mat j (a,r+a • u)).val := by
  let G := base P
  have order : G^P.val.q=1 := congrArg Multiplicative.ofAdd (ThresholdBLSTwistCurve.order P)
  have eqn := congrArg (wire P) (ThresholdBLSPublic.commitment_law P mat G order a u r j)
  rw [←encode_power P a.val,←encode_power P (mat j (a,r+a • u)).val]
  unfold commit
  have readpk : read P (wire P (base P ^ a.val))=raw P (a.val • generator P) := decode P _ (canonical P _)
  rw [readpk,multiple,←raw_generator P,multiple,addition]
  exact eqn

end Foundations.ThresholdBLSTwistWire
