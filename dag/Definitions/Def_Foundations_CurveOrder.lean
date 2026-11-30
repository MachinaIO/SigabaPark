import Definitions.Def_Foundations_CurveModel
import Definitions.Def_Foundations_CurveScalar

/-! # Certified generator order and uniqueness of the discrete logarithm -/
namespace Foundations.CurveOrder
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo Cslib Turing
open CurveModel
theorem discriminant (P : EC) (h : P.Valid) [Fact P.p.Prime] : (curve P).Δ ≠ 0 := by
  have hD : ((4*P.a^3+27*P.b^2 : ℕ) : ZMod P.p) ≠ 0 := by
    exact fun hz => h.2.2.1 (Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ P.p).mp hz))
  have two : (2 : ZMod P.p) ≠ 0 := by
    intro hz
    have hd := (ZMod.natCast_eq_zero_iff 2 P.p).mp hz
    have := Nat.le_of_dvd (by decide : 0<2) hd
    have := h.2.1;omega
  have eq : (curve P).Δ = -(2:ZMod P.p)^4*(4*(P.a:ZMod P.p)^3+27*(P.b:ZMod P.p)^2) := by
    simp [curve,WeierstrassCurve.Δ,WeierstrassCurve.b₂,WeierstrassCurve.b₄,WeierstrassCurve.b₆,
      WeierstrassCurve.b₈];ring
  exact eq ▸ mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ two)) (by exact_mod_cast hD)
theorem generator_ok (P : EC) (h : P.Valid) [Fact P.p.Prime] :
    (curve P).Nonsingular (P.gx : ZMod P.p) (P.gy : ZMod P.p) := by
  apply ((curve P).equation_iff_nonsingular_of_Δ_ne_zero (discriminant P h)).mp
  rw [WeierstrassCurve.Affine.equation_iff]
  have hc := (ZMod.natCast_eq_natCast_iff (P.gy^2) (P.gx^3+P.a*P.gx+P.b) P.p).mpr h.2.2.2.2.2.2.2.1
  simpa [curve] using hc
def gen (P : EC) (h : P.Valid) [Fact P.p.Prime] : (curve P).Point := .some _ _ (generator_ok P h)
theorem raw_gen (P : EC) (h : P.Valid) [Fact P.p.Prime] : raw P (gen P h)=P.gen := by
  simp [gen,raw,DLog.ECParams.gen,ZMod.val_natCast_of_lt h.2.2.2.2.2.1,ZMod.val_natCast_of_lt h.2.2.2.2.2.2.1]
theorem scalar_gen (P : EC) (h : P.Valid) [Fact P.p.Prime] (n : ℕ) :
    P.smul n P.gen = raw P (n • gen P h) := by
  simpa [DLog.ECParams.smul,show raw P 0=none from rfl,raw_gen] using raw_aux P h.2.1 (n.log2+1) n Nat.lt_log2_self (gen P h) 0
theorem order (P : EC) (h : P.Valid) [Fact P.p.Prime] :
    addOrderOf (gen P h)=P.q := by
  haveI : Fact P.q.Prime := ⟨h.2.2.2.2.2.2.2.2.1⟩
  apply addOrderOf_eq_prime_iff.mpr
  refine ⟨raw_inj P ?_,?_⟩
  · rw [←scalar_gen];exact h.2.2.2.2.2.2.2.2.2
  · intro hz
    have hh := congrArg (raw P) hz
    rw [raw_gen] at hh
    contradiction
theorem enc_inj (P : EC) [NeZero P.p] : Function.Injective (fun u : (curve P).Point => P.encPoint (raw P u)) := by
  intro U V hh
  cases U with
  | zero => cases V <;> simp_all [raw,DLog.ECParams.encPoint]
  | some x y _ =>
    cases V with
    | zero => simp [raw,DLog.ECParams.encPoint] at hh
    | some v z _ =>
      simp only [raw,DLog.ECParams.encPoint,DHM.bitsLE_eq_toBits,List.cons.injEq,true_and] at hh
      have fst := congrArg (List.take P.width) hh
      have snd := congrArg (List.drop P.width) hh
      have tk (a b : ℕ) : (toBits P.width a ++ toBits P.width b).take P.width = toBits P.width a := by
        simpa only [length_toBits] using List.take_append_length (l₁:=toBits P.width a) (l₂:=toBits P.width b)
      have dr (a b : ℕ) : (toBits P.width a ++ toBits P.width b).drop P.width = toBits P.width b := by
        simpa only [length_toBits] using List.drop_append_length (l₁:=toBits P.width a) (l₂:=toBits P.width b)
      have inj (a b : ZMod P.p) (he : toBits P.width a.val = toBits P.width b.val) : a=b := by
        apply ZMod.val_injective P.p
        have h1 : a.val < 2^P.width := (ZMod.val_lt a).trans Nat.lt_log2_self
        have h2 : b.val < 2^P.width := (ZMod.val_lt b).trans Nat.lt_log2_self
        simpa only [ModArith.toBits_lt_val h1,ModArith.toBits_lt_val h2] using congrArg val he
      have h1 := inj x v (by simpa only [tk] using fst)
      have h2 := inj y z (by simpa only [dr] using snd)
      subst v;subst z;rfl
theorem encoded_eq (P : EC) (h : P.Valid) (a b : ℕ) : P.elt a=P.elt b ↔ a%P.q=b%P.q := by
  haveI : Fact P.p.Prime := ⟨h.1⟩
  simp only [DLog.ECParams.elt,scalar_gen P h,(enc_inj P).eq_iff,nsmul_eq_nsmul_iff_modEq,order P h]
  rfl
theorem shift (P : EC) (h : P.Valid) (T a n : ℕ) (hn : n<2^(T+1)) :
    P.smulAux (T+1) P.gen n (P.smul a P.gen)=P.smul (a+n) P.gen := by
  haveI : Fact P.p.Prime := ⟨h.1⟩
  rw [←raw_gen P h,raw_gen P h,scalar_gen P h a,scalar_gen P h (a+n),←raw_gen P h,raw_aux P h.2.1 _ _ hn,add_nsmul]
end Foundations.CurveOrder
