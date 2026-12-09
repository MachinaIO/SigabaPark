import Definitions.Def_Foundations_DLog_Group
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic

/-! # The certified natural-coordinate formulas in the affine elliptic-curve group -/
namespace Foundations.CurveModel
open WeierstrassCurve
abbrev EC := DLog.ECParams
abbrev Pt := Option (ℕ × ℕ)
def curve (P : EC) : WeierstrassCurve.Affine (ZMod P.p) :=
  ⟨0,0,0,P.a,P.b⟩
def raw (P : EC) : (curve P).Point → Pt
  | .zero => none
  | .some x y _ => some (x.val,y.val)
theorem raw_inj (P : EC) [NeZero P.p] : Function.Injective (raw P) := by
  intro u v h
  cases u <;> cases v <;> simp_all [raw, (ZMod.val_injective P.p).eq_iff]

theorem cast_sub (p x y : ℕ) (hp : 0<p) :
    ((DLog.ECParams.subm p x y : ℕ) : ZMod p) = (x:ZMod p)-y := by
  have hy := Nat.mod_lt y hp
  simp [DLog.ECParams.subm,ZMod.natCast_mod,Nat.cast_sub (by omega : y%p≤x%p+p)]
theorem cast_inv (P : EC) [Fact P.p.Prime] (hp : 3<P.p) (n : ℕ) :
    ((DLog.ECParams.invm P.p n : ℕ) : ZMod P.p)=(n : ZMod P.p)⁻¹ := by
  rw [DLog.ECParams.invm,DLog.powMod_eq,ZMod.natCast_mod,Nat.cast_pow]
  by_cases h : (n : ZMod P.p)=0
  · simp [h,show P.p-2≠0 by omega]
  · apply eq_inv_of_mul_eq_one_left
    rw [←pow_succ,show P.p-2+1=P.p-1 by omega]
    exact ZMod.pow_card_sub_one_eq_one h

def xy (P : EC) (x y : ℕ) := ((x : ZMod P.p),(y : ZMod P.p))
def norm (P : EC) : Pt → Option (ZMod P.p × ZMod P.p) := Option.map fun a => xy P a.1 a.2
def pair (P : EC) : (curve P).Point → Option (ZMod P.p × ZMod P.p)
  | .zero => none
  | .some x y _ => some (x,y)
theorem norm_raw (P : EC) [NeZero P.p] (u : (curve P).Point) : norm P (raw P u)=pair P u := by
  cases u <;> simp [norm,raw,pair,xy,ZMod.natCast_zmod_val]

theorem match_add (P : EC) [Fact P.p.Prime] (hp : 3<P.p) (A B : (curve P).Point) :
    norm P (P.add (raw P A) (raw P B))=pair P (A+B) := by
  cases A with
  | zero => change norm P (raw P B)=pair P ((0 : (curve P).Point)+B);rw [zero_add,norm_raw]
  | some x y hu =>
    cases B with
    | zero => change norm P (raw P (.some x y hu))=pair P ((.some x y hu : (curve P).Point)+0);rw [add_zero,norm_raw]
    | some v z hv =>
      have neg (x y : ZMod P.p) : (curve P).negY x y = -y := by simp [curve,WeierstrassCurve.Affine.negY]
      have ex : x.val=v.val ↔ x=v := (ZMod.val_injective P.p).eq_iff
      have ey : (y.val+z.val)%P.p=0 ↔ y= -z := by
        rw [← ZMod.val_add,ZMod.val_eq_zero,eq_neg_iff_add_eq_zero]
      simp only [raw,DLog.ECParams.add,Nat.mod_eq_of_lt (ZMod.val_lt x),Nat.mod_eq_of_lt (ZMod.val_lt v),ne_eq,ex,ey]
      by_cases hx : x=v
      · subst v
        by_cases hy : y= -z
        · rw [WeierstrassCurve.Affine.Point.add_of_Y_eq rfl (by simpa only [neg] using hy)]
          simp [hy,norm,pair]
        · rw [WeierstrassCurve.Affine.Point.add_some (by simpa only [not_and,neg] using (fun _ : x=x => hy))]
          simp only [not_true_eq_false,ite_false,hy,pair,norm,Option.map_some,xy,cast_sub P.p _ _ (by omega),ZMod.natCast_mod,
            Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,ZMod.natCast_zmod_val,cast_inv P hp]
          simp [WeierstrassCurve.Affine.slope,neg,hy,curve,WeierstrassCurve.Affine.addX,WeierstrassCurve.Affine.addY,
            WeierstrassCurve.Affine.negY,div_eq_mul_inv,pow_two,←two_mul] <;> constructor <;> ring_nf
      · rw [WeierstrassCurve.Affine.Point.add_some (fun h => hx h.1)]
        simp only [hx,not_false_eq_true,ite_true,pair,norm,Option.map_some,xy,cast_sub P.p _ _ (by omega),
          ZMod.natCast_mod,Nat.cast_mul,ZMod.natCast_zmod_val,cast_inv P hp]
        simp [WeierstrassCurve.Affine.slope,hx,curve,WeierstrassCurve.Affine.addX,WeierstrassCurve.Affine.addY,
          WeierstrassCurve.Affine.negY,div_eq_mul_inv,pow_two,←two_mul] <;> ring

def canonical (P : EC) : Pt → Prop
  | none => True
  | some (x,y) => x<P.p ∧ y<P.p
theorem raw_canonical (P : EC) [NeZero P.p] (u : (curve P).Point) : canonical P (raw P u) := by
  cases u <;> simp [canonical,raw,ZMod.val_lt]

theorem recover (P : EC) (U : Pt) (h : canonical P U) :
    (norm P U).map (fun t => (t.1.val,t.2.val))=U := by
  cases U with
  | none => rfl
  | some t =>
    obtain ⟨x,y⟩ := t
    simp [norm,xy,ZMod.val_natCast_of_lt h.1,ZMod.val_natCast_of_lt h.2]

theorem raw_add (P : EC) [Fact P.p.Prime] (hp : 3<P.p) (A B : (curve P).Point) :
    P.add (raw P A) (raw P B)=raw P (A+B) := by
  have hc : canonical P (P.add (raw P A) (raw P B)) := by
    cases A with
    | zero => exact raw_canonical P B
    | some x y _ =>
      cases B with
      | zero => exact ⟨ZMod.val_lt _,ZMod.val_lt _⟩
      | some v z _ =>
        simp only [raw,DLog.ECParams.add]
        split <;> (try split) <;> simp [canonical,DLog.ECParams.subm,Nat.mod_lt _ (by omega : 0<P.p)]
  rw [←recover P _ hc,match_add P hp,←norm_raw,recover P _ (raw_canonical P _)]

theorem raw_aux (P : EC) [Fact P.p.Prime] (hp : 3<P.p) (k n : ℕ) (hn : n<2^k) (U B : (curve P).Point) :
    P.smulAux k (raw P U) n (raw P B)=raw P (B+n • U) := by
  induction k generalizing U n B with
  | zero => have h : n=0 := by simpa using hn
            simp [h,DLog.ECParams.smulAux]
  | succ k ih =>
    have half : n/2<2^k := by rw [pow_succ] at hn;omega
    by_cases h : n=0
    · simp [h,DLog.ECParams.smulAux]
    · simp only [DLog.ECParams.smulAux,h,ite_false,raw_add P hp]
      by_cases b : n%2=1
      · rw [if_pos b,ih _ half]
        apply congrArg (raw P)
        rw [←two_nsmul,←mul_nsmul,add_assoc,←succ_nsmul']
        congr 2 <;> omega
      · rw [if_neg b,ih _ half,←two_nsmul,←mul_nsmul,show 2*(n/2)=n by omega]

end Foundations.CurveModel
