import Definitions.Def_Foundations_OPRFReceiverArithmetic
import Mathlib.FieldTheory.Finite.Basic

/-! # Group semantics of the §11.6.3 tape receiver
The group is represented by units modulo p killed by q and the nonzero blinder
is an actual unit modulo the prime q. The receiver's response conversion holds
for every incoming group response, including a malicious sender response. -/
namespace Foundations.OPRFReceiverArithmetic
open SigabaNeo OPRFRegisterPower
variable {p q : ℕ} [Fact q.Prime] [NeZero p]

def residue (x : (ZMod p)ˣ) := (x : ZMod p).val
private theorem powVal {m : ℕ} [NeZero m] (x : ZMod m) (e : ℕ) :
    (x^e).val=x.val^e%m := by rw [← ZMod.val_natCast m,Nat.cast_pow,ZMod.natCast_zmod_val]
private theorem pv (x : (ZMod p)ˣ) (e : ℕ) : residue (x^e) = (residue x)^e%p :=
  powVal _ _
private theorem mv (x y : (ZMod p)ˣ) : residue (x*y) = (residue x)*(residue y)%p :=
  ZMod.val_mul _ _

theorem blind_group (w : ℕ) (hp : 1<p) (room : 2*p≤2^w) (qp : q≤p)
    (a g : (ZMod p)ˣ) (r : (ZMod q)ˣ) (t : ZMod q) :
    (blind w p).M.run (packet w (residue a) (residue g) (r : ZMod q).val t.val) =
      PMF.pure (num w (residue (a^(r : ZMod q).val * g^t.val))) := by
  have h (x : ZMod q) : x.val < 2^w := by have := x.val_lt;omega
  rw [blind_run w p (residue a) (residue g) (r : ZMod q).val t.val room hp (ZMod.val_lt _) (ZMod.val_lt _) (h _) (h _),mv,pv,pv,Nat.mul_mod_mod]

theorem unblind_group (w : ℕ) (hp : 1<p) (room : 2*p≤2^w) (qp : q≤p)
    (z u : (ZMod p)ˣ) (hu : u^q=1) (r : (ZMod q)ˣ) (t : ZMod q) :
    (unblind w p q).M.run (packet w (residue z) (residue u) (r : ZMod q).val t.val) =
      PMF.pure (num w (residue ((z / u^t.val)^((r⁻¹ : (ZMod q)ˣ) : ZMod q).val))) := by
  have hq : 1<q := (Fact.out : q.Prime).one_lt
  have iU : u^(q-1)=u⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [←pow_succ,show q-1+1=q by omega,hu]
  have iR : (r : ZMod q)^(q-2) = ((r⁻¹ : (ZMod q)ˣ) : ZMod q) := by
    have h : r^(q-2)=r⁻¹ := by
      apply eq_inv_of_mul_eq_one_left
      rw [←pow_succ,show q-2+1=q-1 by omega,ZMod.units_pow_card_sub_one_eq_one q]
    exact_mod_cast h
  have ir := congrArg ZMod.val iR
  rw [powVal] at ir
  have h := t.val_lt
  rw [unblind_run w p q (residue z) (residue u) (r : ZMod q).val t.val room hp hq qp (ZMod.val_lt _) (ZMod.val_lt _) (ZMod.val_lt _) (by omega),ir]
  rw [div_eq_mul_inv,← inv_pow,← iU,pv,mv,pv,pv,Nat.mul_mod_mod]

end Foundations.OPRFReceiverArithmetic
