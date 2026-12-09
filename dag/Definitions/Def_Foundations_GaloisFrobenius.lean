import Definitions.Def_Foundations_GaloisPolynomial
import CslibFrontier.Foundations.FieldTheory.Finite.Trinomial

/-! Section 9.7. Binary arithmetic for a Frobenius irreducibility certificate.
Two folds suffice for squaring a 128-bit input; the modular identity for each
fold is unconditional. The low polynomial is 1 + X + X² + X⁷. -/
namespace Foundations.GaloisFrobenius
open Polynomial Cslib GaloisPolynomial

def mulCode : ℕ → ℕ → ℕ → ℕ
  | 0,_,_ => 0
  | n+1,a,b => (if b &&& 1 = 1 then a else 0) ^^^ (mulCode n a (b >>> 1) <<< 1)

theorem mulCode_eq (n a b : ℕ) (h : b < 2^n) : mulCode n a b = clmul a b := by
  induction n generalizing b with
  | zero => have : b=0 := by simpa using h
            simp [this,mulCode]
  | succ n ih =>
    rw [mulCode,clmul_step,ih]
    rw [Nat.shiftRight_eq_div_pow]
    rw [pow_succ] at h
    omega

def foldCode (a : ℕ) : ℕ :=
  let h := a >>> 128
  (a &&& (2^128-1)) ^^^ h ^^^ (h <<< 1) ^^^ (h <<< 2) ^^^ (h <<< 7)

noncomputable def elt (a : ℕ) : R := AdjoinRoot.mk modulus (polyOfCode a)

theorem fold_eq (a : ℕ) : elt (foldCode a) = elt a := by
  have hs := congrArg (AdjoinRoot.mk modulus) (polyOfCode_eq_and_add_shiftRight a 128)
  simp only [map_add,map_mul,map_pow,AdjoinRoot.mk_X] at hs
  change elt a = elt (a &&& (2^128-1)) + theta^128*elt (a >>> 128) at hs
  rw [hs,relation]
  simp only [foldCode,elt,polyOfCode_xor,polyOfCode_shiftLeft,map_add,map_mul,map_pow,AdjoinRoot.mk_X,
    theta,pow_one]
  ring

def times (a b : ℕ) := foldCode (foldCode (mulCode 128 a b))
theorem times_eq (a b : ℕ) (hb : b<2^128) : elt (times a b) = elt a * elt b := by
  rw [times,fold_eq,fold_eq,mulCode_eq 128 a b hb,elt,polyOfCode_clmul,map_mul]
  rfl

theorem elt_one : elt 1 = 1 := by simp [elt,polyOfCode_one]
theorem elt_two : elt 2 = theta := by
  rw [show 2=1 <<< 1 by decide,elt,polyOfCode_shiftLeft,polyOfCode_one,pow_one,mul_one,AdjoinRoot.mk_X]
  rfl

end Foundations.GaloisFrobenius
