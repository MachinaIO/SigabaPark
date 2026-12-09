import Definitions.Def_Foundations_CMACDoubling
import Definitions.Def_Foundations_PrefixCBCExpansion

/-! # The actual CMAC doubling schedule permutes fixed-width blocks for every odd reduction word -/
namespace Foundations.CMACMaskPermutation
open SigabaNeo Cslib PrefixCBCExpansion
abbrev W := List Bool

theorem odd_tail (x r : W) (h : x.length=r.length) :
    OTP.xorWord (x++[false]) (r++[true]) = OTP.xorWord x r ++ [true] := by
  induction x generalizing r with
  | nil => obtain rfl : r=[] := List.length_eq_zero_iff.mp h.symm; rfl
  | cons a x ih =>
    cases r with
    | nil => simp at h
    | cons b r => simp [ih r (by simpa using h)]

theorem odd_inj (r : W) (a b : Bool) (x y : W) (hx : x.length=r.length) (hy : y.length=r.length)
    (eq : CMACDoubling.double (r++[true]) (a::x)=CMACDoubling.double (r++[true]) (b::y)) :
    a::x=b::y := by
  have on (z : W) (hz : z.length=r.length) : CMACDoubling.double (r++[true]) (true::z) =
      OTP.xorWord z r ++ [true] := odd_tail z r hz
  have off (z : W) : CMACDoubling.double (r++[true]) (false::z)=z++[false] := rfl
  cases a <;> cases b
  · rw [off,off] at eq;rw [List.append_cancel_right eq]
  · rw [off,on _ hy] at eq;have := congrArg List.getLast? eq;simp at this
  · rw [on _ hx,off] at eq;have := congrArg List.getLast? eq;simp at this
  · rw [on _ hx,on _ hy] at eq
    have h := congrArg (fun z => OTP.xorWord z r) (List.append_cancel_right eq)
    simpa [OTP.xorWord_xorWord_right] using congrArg (List.cons true) h

def mask {n : ℕ} (r : W) (a : Block n) :=
  PRF.wordFun n (CMACDoubling.double (r++[true]) (PRF.funWord a))

theorem inverse_image {n : ℕ} (r : W) (hr : r.length+1=n) (a : Block n) :
    PRF.funWord (mask r a)=CMACDoubling.double (r++[true]) (PRF.funWord a) := by
  have h : (PRF.funWord a)≠[] := by intro e;have := PRF.funWord_length a;rw [e] at this;simp at this;omega
  have l := (CMACDoubling.width (r++[true]) _ h).trans (PRF.funWord_length a)
  exact (congrArg (fun j => PRF.funWord (PRF.wordFun j (CMACDoubling.double (r++[true]) (PRF.funWord a)))) l.symm).trans (PRF.funWord_wordFun _)

theorem inj {n : ℕ} (r : W) (hr : r.length+1=n) : Function.Injective (mask (n:=n) r) := by
  intro a b eq
  have eq' := congrArg PRF.funWord eq
  simp only [inverse_image r hr] at eq'
  have la := PRF.funWord_length a
  have lb := PRF.funWord_length b
  have same : PRF.funWord a=PRF.funWord b := by
    cases h : PRF.funWord a with
    | nil => rw [h] at la;simp at la;omega
    | cons x xs =>
      cases j : PRF.funWord b with
      | nil => rw [j] at lb;simp at lb;omega
      | cons y ys =>
        rw [h,j] at eq';rw [h] at la;rw [j] at lb
        exact odd_inj r x y xs ys (by simp at la;omega) (by simp at lb;omega) eq'
  simpa only [PRF.wordFun_funWord] using congrArg (PRF.wordFun n) same

noncomputable def permutation {n : ℕ} (r : W) (hr : r.length+1=n) : Block n ≃ Block n :=
  Equiv.ofBijective _ (Finite.injective_iff_bijective.mp (inj r hr))

end Foundations.CMACMaskPermutation
