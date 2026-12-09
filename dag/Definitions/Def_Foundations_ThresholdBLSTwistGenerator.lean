import Definitions.Def_Foundations_ThresholdBLSTwistCurve

/-! Generator, checked order, and executable public linear combinations in G2. -/
namespace Foundations.ThresholdBLSTwistCurve
open SigabaNeo SigabaNeo.Lattices.Algo Pairing WeierstrassCurve ThresholdBLSTwistField
variable (P : Certified.Params)
local instance : Fact P.val.p.Prime := ⟨(Params.primes_of_check P.property.1).1⟩

theorem generator_ok : (curve P).Nonsingular (embed P P.val.gx2) (embed P P.val.gy2) := by
  have ct := P.property.1
  simp only [Params.check,Bool.and_eq_true] at ct
  have tw := ct.1.2
  simp only [Params.twistOK,Bool.and_eq_true,beq_iff_eq] at tw
  have form := congrArg (embed P) tw.1.1.2
  have hp := (Params.primes_of_check P.property.1).1.pos
  rw [Affine.nonsingular_iff]
  constructor
  · simpa [Affine.equation_iff,curve,embed,Target.embed_mul _ hp,Target.embed_add,pow_succ] using form
  · right
    simp only [curve,zero_mul,sub_zero]
    intro e
    have hsum := (plus_zero P _ _).2 e
    have canon := BLSKeyEncoding.gen P
    rw [coords_embed P _ canon.2] at hsum
    have dbl : P.val.add2 P.val.gen2 P.val.gen2=none := by simp [Params.gen2,Params.add2,hsum]
    have two : P.val.smul2 2 P.val.gen2=none := by
      unfold Params.smul2 Pairing.binary
      rw [show DLog.bitsLE ((2:ℕ).log2+1) 2=[false,true] by decide]
      exact dbl
    have zero : P.val.smul2 0 P.val.gen2=none := rfl
    have same := BLSKeyEncoding.unique P ⟨2,two_lt_q P⟩ ⟨0,(two_lt_q P).trans_le' (by decide)⟩
      (show P.val.encTwist (P.val.smul2 2 P.val.gen2)=P.val.encTwist (P.val.smul2 0 P.val.gen2) by rw [two,zero])
    exact (by decide : (2:ℕ)≠0) (congrArg Fin.val same)

noncomputable def generator : Pt P := .some _ _ (generator_ok P)

theorem raw_generator : raw P (generator P)=P.val.gen2 := by
  have h := BLSKeyEncoding.gen P
  simp [generator,raw,coords_embed P _ h.1,coords_embed P _ h.2,Params.gen2]

theorem multiple (x : Pt P) (n : ℕ) : P.val.smul2 n (raw P x)=raw P (n • x) := by
  let step := fun (s : TwistPoint) (b : Bool) =>
    if b then P.val.add2 (P.val.add2 s s) (raw P x) else P.val.add2 s s
  have loop (l : List Bool) : l.reverse.foldl step none=raw P (val l • x) := by
    induction l with
    | nil => simp [val,raw]
    | cons b bs ih =>
      simp only [List.reverse_cons,List.foldl_append,List.foldl_cons,List.foldl_nil,ih]
      cases b <;> simp only [step,Bool.false_eq_true,ite_false,ite_true,addition,val_cons,Bool.toNat_false,
        Bool.toNat_true,zero_add,two_mul,add_nsmul,one_nsmul] <;> congr 1 <;> abel
  change (DLog.bitsLE _ n).reverse.foldl step none=_
  rw [loop,DHM.bitsLE_eq_toBits,ModArith.toBits_lt_val Nat.lt_log2_self]

theorem order : P.val.q • generator P=0 := by
  have ct := P.property.1
  simp only [Params.check,Bool.and_eq_true] at ct
  have h := ct.1.2
  simp only [Params.twistOK,Bool.and_eq_true,beq_iff_eq] at h
  have he := (multiple P (generator P) P.val.q).symm
  rw [raw_generator,h.1.2] at he
  cases eqn : P.val.q • generator P with
  | zero => rfl
  | some x y xy => rw [eqn] at he;cases he

def wire (x : Multiplicative (Pt P)) := P.val.encTwist (raw P x.toAdd)
noncomputable def base : Multiplicative (Pt P) := Multiplicative.ofAdd (generator P)

theorem encode_power (n : ℕ) : wire P (base P ^ n)=P.val.g2 n := by
  change P.val.encTwist (raw P (n • generator P))=P.val.encTwist (P.val.smul2 n P.val.gen2)
  rw [←multiple,raw_generator]

end Foundations.ThresholdBLSTwistCurve
