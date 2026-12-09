import Definitions.Def_Foundations_ThresholdBLSTwistField

/-! The committed twist formulas act by the affine curve group law. -/
namespace Foundations.ThresholdBLSTwistCurve
open Pairing WeierstrassCurve ThresholdBLSTwistField
variable (P : Certified.Params)
local instance : Fact P.val.p.Prime := ⟨(Params.primes_of_check P.property.1).1⟩

def curve : WeierstrassCurve.Affine (K P) := ⟨0,0,0,embed P P.val.twistA,embed P P.val.twistB⟩
abbrev Pt := (curve P).Point
def raw : Pt P → TwistPoint
  | .zero => none
  | .some x y _ => some (coords P x,coords P y)
def norm (U : TwistPoint) := U.map fun xy => (embed P xy.1,embed P xy.2)
def pair : Pt P → Option (K P × K P)
  | .zero => none
  | .some x y _ => some (x,y)

theorem eq_coords (x y : K P) : coords P x=coords P y ↔ x=y :=
  ⟨fun h => by simpa only [embed_coords] using congrArg (embed P) h,fun h => congrArg _ h⟩

theorem norm_raw (u : Pt P) : norm P (raw P u)=pair P u := by cases u <;> simp [norm,raw,pair,embed_coords]

theorem canonical (u : Pt P) : BLSKeyEncoding.canonical P (raw P u) := by
  cases u <;> simp [raw,BLSKeyEncoding.canonical,BLSKeyEncoding.good,coords,ZMod.val_lt]

theorem inj {u v : TwistPoint} (hu : BLSKeyEncoding.canonical P u) (hv : BLSKeyEncoding.canonical P v)
    (e : norm P u=norm P v) : u=v := by
  cases u <;> cases v <;> simp_all only [norm,Option.map_none,Option.map_some,reduceCtorEq,Option.some.injEq,Prod.mk.injEq]
  rename_i x y
  exact Prod.ext ((coords_embed P _ hu.1).symm.trans ((congrArg (coords P) e.1).trans (coords_embed P _ hv.1)))
    ((coords_embed P _ hu.2).symm.trans ((congrArg (coords P) e.2).trans (coords_embed P _ hv.2)))

theorem plus_zero (y z : K P) : F2.add P.val.p (coords P y) (coords P z)=(0,0) ↔ y= -z := by
  have ha := Target.embed_add P.val (coords P y) (coords P z)
  change embed P _ = embed P _+embed P _ at ha
  rw [embed_coords,embed_coords] at ha
  constructor
  · intro he;rw [he,show embed P (0,0)=0 from Target.embed_zero _] at ha;exact eq_neg_iff_add_eq_zero.mpr ha.symm
  · intro e
    have h : embed P (F2.add P.val.p (coords P y) (coords P z))=embed P (0,0) :=
      ha.trans ((eq_neg_iff_add_eq_zero.mp e).trans (Target.embed_zero P.val).symm)
    have hp := (Params.primes_of_check P.property.1).1.pos
    have good : BLSKeyEncoding.good P (F2.add P.val.p (coords P y) (coords P z)) := ⟨Nat.mod_lt _ hp,Nat.mod_lt _ hp⟩
    simpa only [coords_embed P _ good,coords_embed P _ (show BLSKeyEncoding.good P (0,0) from ⟨hp,hp⟩)] using congrArg (coords P) h

theorem addition (a b : Pt P) : P.val.add2 (raw P a) (raw P b)=raw P (a+b) := by
  apply inj P (BLSKeyEncoding.closed P _ _ (canonical P _) (canonical P _)) (canonical P _)
  rw [norm_raw]
  have hp := (Params.primes_of_check P.property.1).1.pos
  have mul (x y : F2) : embed P (F2.mul P.val.p x y)=embed P x*embed P y := Target.embed_mul P.val hp x y
  have add (x y : F2) : embed P (F2.add P.val.p x y)=embed P x+embed P y := Target.embed_add P.val x y
  have three : embed P (3,0)=3 := by ext <;> simp [embed,Target.embed]
  have neg (x y : K P) : (curve P).negY x y= -y := by simp [curve,Affine.negY]
  cases a with
  | zero => change norm P (raw P b)=pair P (0+b);rw [zero_add,norm_raw]
  | some x y hx =>
    cases b with
    | zero => change norm P (raw P (.some x y hx))=pair P ((.some x y hx : Pt P)+0);rw [add_zero,norm_raw]
    | some z t hz =>
      simp only [raw,Params.add2,eq_coords,plus_zero]
      by_cases eqx : x=z
      · subst z
        by_cases eqy : y= -t
        · rw [Affine.Point.add_of_Y_eq rfl (by simpa only [neg] using eqy)]
          simp [eqy,norm,pair]
        · rw [Affine.Point.add_some (by simpa only [not_and,neg] using (fun _ : x=x => eqy))]
          simp only [eqy,and_false,ite_false,ite_true,norm,pair,Option.map_some,mul,add,sub,inv,embed_coords,three]
          simp [Affine.slope,curve,eqy,Affine.addX,Affine.addY,Affine.negY,div_eq_mul_inv,pow_two,←two_mul] <;> (try constructor) <;> ring
      · rw [Affine.Point.add_some (fun h => eqx h.1)]
        simp only [eqx,false_and,ite_false,norm,pair,Option.map_some,mul,sub,inv,embed_coords]
        simp [Affine.slope,curve,eqx,Affine.addX,Affine.addY,Affine.negY,div_eq_mul_inv,pow_two]
        have invdiff : (z-x)⁻¹= -(x-z)⁻¹ := by rw [←inv_neg,neg_sub]
        simp only [invdiff] <;> (try constructor) <;> ring

end Foundations.ThresholdBLSTwistCurve
