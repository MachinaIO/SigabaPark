import Definitions.Def_Foundations_BLSKeyEncoding
import Mathlib.NumberTheory.LegendreSymbol.Basic

/-! The field of quadratic twist coordinates for the committed certified pairing. -/
namespace Foundations.ThresholdBLSTwistField
open Pairing BLSArithmetic
variable (P : Certified.Params)
abbrev K := Target.K P.val
local instance : Fact P.val.p.Prime := ⟨(Params.primes_of_check P.property.1).1⟩
theorem residue : P.val.p%4=3 := by
  have h := P.property.1
  simp only [Params.check,Params.towerOK,Bool.and_eq_true,beq_iff_eq] at h
  exact h.1.1.1.2.1

instance irreducible : Fact (∀ r : ZMod P.val.p,r^2≠ -1+0*r) := by
  constructor
  intro r hr
  exact ZMod.mod_four_ne_three_of_sq_eq_neg_one (by simpa using hr : r^2= -1) (residue P)

abbrev embed (x : F2) := Target.embed P.val x
def coords (x : K P) : F2 := (x.re.val,x.im.val)
theorem coords_embed (x : F2) (h : BLSKeyEncoding.good P x) : coords P (embed P x)=x := by
  ext <;> simp [coords,embed,Target.embed,ZMod.val_natCast_of_lt h.1,ZMod.val_natCast_of_lt h.2]

theorem embed_coords (x : K P) : embed P (coords P x)=x := by ext <;> simp [embed,coords,Target.embed]

theorem sub (x y : F2) : embed P (F2.sub P.val.p x y)=embed P x-embed P y := by
  ext <;> simp [embed,Target.embed,F2.sub,CurveModel.cast_sub _ _ _ (Params.primes_of_check P.property.1).1.pos]

theorem inv (x : F2) : embed P (F2.inv P.val.p x)=(embed P x)⁻¹ := by
  have hc := valid P
  letI : Fact P.val.curve.p.Prime := ⟨hc.1⟩
  have d := CurveModel.cast_inv P.val.curve hc.2.1 ((x.1*x.1+x.2*x.2)%P.val.p)
  change ((DLog.ECParams.invm P.val.p ((x.1*x.1+x.2*x.2)%P.val.p) : ℕ) : ZMod P.val.p) = ((((x.1*x.1+x.2*x.2)%P.val.p : ℕ) : ZMod P.val.p))⁻¹ at d
  simp only [ZMod.natCast_mod,Nat.cast_add,Nat.cast_mul] at d
  ext <;> simp [embed,Target.embed,F2.inv,CurveModel.cast_sub _ _ _ (Params.primes_of_check P.property.1).1.pos,
    ZMod.natCast_mod,d,QuadraticAlgebra.inv_def,QuadraticAlgebra.norm_def,pow_two] <;> ring

theorem two_lt_q : 2<P.val.q := by
  obtain ⟨hp,hq⟩ := Params.primes_of_check P.property.1
  have h := (Params.exact_degree_of_check P.property.1).2 1 (by decide)
    (show 1<P.val.k by cases e : P.val.sextic <;> simp [Params.k,Params.n,e])
  have odd := hp.odd_of_ne_two (by have hc := (valid P).2.1;change 3<P.val.p at hc;omega)
  by_contra lo
  have eqn : P.val.q=2 := by have := hq.two_le;omega
  exact h (by simpa [eqn,Nat.odd_iff] using odd)

end Foundations.ThresholdBLSTwistField
