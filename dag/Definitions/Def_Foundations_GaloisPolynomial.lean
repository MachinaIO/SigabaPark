import Definitions.Def_Foundations_GaloisMultiplyTape
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Data.ZMod.Basic

namespace Foundations.GaloisPolynomial
open SigabaNeo Polynomial GaloisBinary
noncomputable def polynomial (n : ℕ) : (ZMod 2)[X] := X^n-(X^7+X^2+X+1)
noncomputable abbrev modulus := polynomial 128
theorem modulus_binary (n : ℕ) : polynomial n = X^n + X^7 + X^2 + X + 1 := by
  rw [polynomial,sub_eq_add_neg,CharTwo.neg_eq]
  abel

abbrev R := AdjoinRoot modulus
noncomputable def theta : R := AdjoinRoot.root modulus
noncomputable def decode (a : W) : R := eval theta a

theorem root_relation (n : ℕ) :
    let x := AdjoinRoot.root (polynomial n)
    x^n = x^7+x^2+x+1 := by
  let x := AdjoinRoot.root (polynomial n)
  change x^n = x^7+x^2+x+1
  apply sub_eq_zero.mp
  have h := AdjoinRoot.eval₂_root (polynomial n)
  change Polynomial.eval₂ (AdjoinRoot.of (polynomial n)) x (X^n-(X^7+X^2+X+1)) = 0 at h
  simpa only [eval₂_sub,eval₂_add,eval₂_X_pow,eval₂_X,eval₂_one] using h

theorem relation : theta^128 = theta^7+theta^2+theta+1 := root_relation 128

theorem two : (1 : R)+1=0 := by
  have h := congrArg (AdjoinRoot.of modulus) (CharTwo.add_self_eq_zero (1 : ZMod 2))
  simpa using h

theorem product_law (a b : W) (ha : a.length=128) : decode (product a b)=decode a * decode b :=
  eval_product two theta relation a b ha

end Foundations.GaloisPolynomial
