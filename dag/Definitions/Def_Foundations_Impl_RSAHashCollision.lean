import Definitions.Def_Foundations_RSA
import Mathlib.Data.Int.GCD
import Mathlib.GroupTheory.OrderOfElement

/-! # Extracting an RSA root from a hash collision
Boneh–Shoup §10.6.2, Theorems 10.6 and 10.7, pp. 416–417.
Compute the Bézout coefficients by the extended Euclidean algorithm. Ordering
the two branches by their exponents makes the nonzero difference a natural
number strictly below the prime public exponent. -/

namespace Foundations.RSAHashCollision

variable {U : Type} [CommGroup U]

def hash (e : ℕ) (y : U) (x : U × Fin e) : U := x.1^e * y^x.2.val

/-- Given an e-th root of y^d, compute an e-th root of y when gcd(e,d)=1. -/
def recover (e d : ℕ) (y w : U) : U := y^(Nat.gcdA e d) * w^(Nat.gcdB e d)

theorem recover_pow {e d : ℕ} (hc : e.Coprime d) (y w : U) (hw : w^e=y^d) :
    (recover e d y w)^e=y := by
  have he := Nat.gcd_eq_gcd_ab e d
  rw [show e.gcd d = 1 from hc] at he
  have sw (v : U) (a : ℤ) (t : ℕ) : (v^a)^t = (v^t)^a := by
    rw [← zpow_natCast,← zpow_mul, mul_comm, zpow_mul,zpow_natCast]
  rw [recover,mul_pow,sw w,hw,← zpow_natCast,← zpow_mul,← zpow_natCast y d,← zpow_mul,
    ← zpow_add]
  convert zpow_one y using 1
  congr 1
  push_cast at he
  linarith

def fromCollision (e : ℕ) (y : U) (x x' : U × Fin e) : U :=
  if x.2.val < x'.2.val then recover e (x'.2.val-x.2.val) y (x.1/x'.1)
  else recover e (x.2.val-x'.2.val) y (x'.1/x.1)

private theorem ordered {e : ℕ} (he : e.Prime) (y : U) (x x' : U × Fin e)
    (hlt : x.2.val < x'.2.val) (hc : hash e y x = hash e y x') :
    (recover e (x'.2.val-x.2.val) y (x.1/x'.1))^e = y := by
  let d := x'.2.val-x.2.val
  have hd : 0 < d := Nat.sub_pos_of_lt hlt
  have he' : d < e := (Nat.sub_le _ _).trans_lt x'.2.isLt
  have cop : e.Coprime d := he.coprime_iff_not_dvd.mpr fun h => (Nat.not_le_of_lt he') (Nat.le_of_dvd hd h)
  apply recover_pow cop
  rw [div_pow,div_eq_iff_eq_mul]
  refine mul_right_cancel (b := y^x.2.val) ?_
  change x.1^e*y^x.2.val = (y^d*x'.1^e)*y^x.2.val
  calc
    _ = x'.1^e*y^x'.2.val := hc
    _ = x'.1^e*(y^d*y^x.2.val) := by rw [← pow_add, Nat.sub_add_cancel hlt.le]
    _ = _ := by ac_rfl

theorem extracts {e : ℕ} (he : e.Prime) (inj : Function.Injective (fun x : U => x^e))
    (y : U) (x x' : U × Fin e) (hd : x≠x') (hc : hash e y x=hash e y x') :
    fromCollision e y x x' ^ e = y := by
  have hn : x.2.val ≠ x'.2.val := by
    intro h
    apply hd
    apply Prod.ext
    · apply inj
      unfold hash at hc
      rw [h] at hc
      exact mul_right_cancel hc
    · exact Fin.ext h
  unfold fromCollision
  split
  · exact ordered he y x x' ‹_› hc
  · exact ordered he y x' x (by omega) hc.symm

/-- RSA specialization: coprimality with the unit group order suffices to make
the power map injective. -/
theorem rsa_extracts {N e : ℕ} [NeZero N] (he : e.Prime)
    (hc : (Nat.card (ZMod N)ˣ).Coprime e) (y : (ZMod N)ˣ) (x x' : (ZMod N)ˣ × Fin e)
    (hd : x≠x') (heq : hash e y x=hash e y x') : fromCollision e y x x' ^ e = y := by
  apply extracts he _ y x x' hd heq
  exact (powCoprime hc).injective

/-- Conversion succeeds whenever the two submitted inputs form a collision. The
statement holds under any joint law of the public RSA unit and the two submissions. -/
theorem collision_le_inversion {N e : ℕ} [NeZero N] (he : e.Prime)
    (hc : (Nat.card (ZMod N)ˣ).Coprime e)
    (μ : PMF ((ZMod N)ˣ × ((ZMod N)ˣ × Fin e) × ((ZMod N)ˣ × Fin e))) :
    prob μ (fun z => z.2.1 ≠ z.2.2 ∧ hash e z.1 z.2.1 = hash e z.1 z.2.2) ≤
    prob μ (fun z => (fromCollision e z.1 z.2.1 z.2.2)^e=z.1) := by
  unfold prob
  apply ENNReal.toReal_mono (by
    apply ne_top_of_le_ne_top ENNReal.one_ne_top
    exact (μ.toOuterMeasure.mono (Set.subset_univ _)).trans_eq
      ((PMF.toOuterMeasure_apply_eq_one_iff _ _).mpr (Set.subset_univ _)))
  apply μ.toOuterMeasure.mono
  intro z hz
  exact rsa_extracts he hc z.1 z.2.1 z.2.2 hz.1 hz.2

end Foundations.RSAHashCollision
