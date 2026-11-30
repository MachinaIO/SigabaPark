import Cslib.Crypto.Protocols.SecretSharing.Shamir
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Lagrange

/-! Boneh–Shoup §22.1.1, pp. 927–929. Parties numbered 1 through N
evaluate a polynomial over the prime field. Uniform coefficients are an ideal
finite probability law. The reconstruction and privacy claims concern this
law; the fair-bit machine model has a different sampling interface. -/
namespace Foundations.PrimeShamir
open Cslib.Crypto.Protocols.SecretSharing

variable {q N t : ℕ} [Fact q.Prime]

def point (i : Fin N) : ZMod q := (i.val+1 : ℕ)

def params (ht : 0<t) (hN : t≤N) (hq : N<q) : Shamir.Params (ZMod q) (Fin N) where
  threshold := t-1
  threshold_lt_card := by simp; omega
  point := point
  point_injective := by
    intro i j h
    have he := congrArg ZMod.val h
    simp only [point,ZMod.val_natCast,Nat.mod_eq_of_lt (show i.val+1<q by omega),
      Nat.mod_eq_of_lt (show j.val+1<q by omega)] at he
    exact Fin.ext (by omega)
  point_nonzero := by
    intro i h
    have he := congrArg ZMod.val h
    simp only [point,ZMod.val_natCast,Nat.mod_eq_of_lt (show i.val+1<q by omega),ZMod.val_zero] at he
    omega

noncomputable def scheme (ht : 0<t) (hN : t≤N) (hq : N<q) :=
  Shamir.scheme (params ht hN hq)

theorem authorized (ht : 0<t) (hN : t≤N) (hq : N<q) (J : Finset (Fin N)) :
    (scheme ht hN hq).authorized J ↔ t ≤ J.card := by
  change t-1+1 ≤ _ ↔ _
  omega

/-- Lagrange coefficients depend only on the chosen nodes and evaluation point. -/
noncomputable def weight (J : Finset (ZMod q)) (y j : ZMod q) :=
  (Lagrange.basis J id j).eval y

theorem interpolation (J : Finset (ZMod q)) (y : ZMod q) (f : Polynomial (ZMod q))
    (hf : f.degree < J.card) :
    f.eval y = ∑ j ∈ J, weight J y j * f.eval j := by
  have he := congrArg (Polynomial.eval y) (Lagrange.eq_interpolate (v := id) Function.injective_id.injOn hf)
  simpa [weight,Lagrange.interpolate_apply,Polynomial.eval_finsetSum,mul_comm] using he

theorem in_exponent {G : Type} [CommGroup G] (g : G) (hg : g^q=1)
    (J : Finset (ZMod q)) (y : ZMod q) (f : Polynomial (ZMod q)) (hf : f.degree < J.card) :
    ∏ j ∈ J, (g^(f.eval j).val)^(weight J y j).val = g^(f.eval y).val := by
  let a := ∑ j ∈ J, (f.eval j).val*(weight J y j).val
  have ha : (a : ZMod q) = f.eval y := by simpa [a,mul_comm] using (interpolation J y f hf).symm
  have hmod : g^(a%q) = g^a := by
    conv_rhs => rw [← Nat.mod_add_div a q,pow_add,pow_mul,hg,one_pow,mul_one]
  simp only [← pow_mul,Finset.prod_pow_eq_pow_sum]
  change g^a = g^(f.eval y).val
  rw [← ha,ZMod.val_natCast,hmod]

end Foundations.PrimeShamir
