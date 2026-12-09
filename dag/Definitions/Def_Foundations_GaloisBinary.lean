import Definitions.Def_Foundations_Impl_OTP
import Mathlib.Algebra.CharP.Two

/-! GHASH multiplication in the polynomial basis, in increasing coefficient order.
The first bit represents the constant coefficient. The short XOR mask has nonzero
coefficients precisely at degrees 0, 1, 2, and 7. -/
namespace Foundations.GaloisBinary
abbrev W := List Bool
def mask : W := [true,true,true,false,false,false,false,true]
def shift (a : W) :=
  let s := false :: a.take 127
  if (a.drop 127).headD false then OTP.xorWord s mask else s
def multiply (a : W) : W → W → W
  | [], acc => acc
  | b::bs, acc => multiply (shift a) bs (if b then OTP.xorWord acc a else acc)
def product (a b : W) := multiply a b (List.replicate 128 false)
theorem shift_length (a : W) (h : a.length = 128) : (shift a).length = 128 := by
  simp [shift,h]; split <;> simp [h]
theorem multiply_length (a b acc : W) : (multiply a b acc).length = acc.length := by
  induction b generalizing a acc with
  | nil => rfl
  | cons x xs ih => rw [multiply,ih]; cases x <;> simp

variable {F : Type} [CommRing F]
def digit (b : Bool) : F := if b then 1 else 0
def eval (x : F) : W → F
  | [] => 0
  | b::bs => digit b + x * eval x bs
theorem eval_append (x : F) (a b : W) : eval x (a++b) = eval x a + x^a.length * eval x b := by
  induction a with
  | nil => simp [eval]
  | cons i is ih => simp [eval,ih,pow_succ]; ring
theorem eval_zeros (x : F) (n : ℕ) : eval x (List.replicate n false) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ,eval,digit,ih]
theorem digit_xor (h2 : (1 : F)+1=0) (a b : Bool) : digit (F:=F) (xor a b) = digit a + digit b := by
  cases a <;> cases b <;> simp [digit,h2]
theorem eval_xor (h2 : (1 : F)+1=0) (x : F) (a b : W) (h : b.length ≤ a.length) :
    eval x (OTP.xorWord a b) = eval x a + eval x b := by
  induction a generalizing b with
  | nil => have : b=[] := by simpa using h
           subst b; simp [eval]
  | cons i is ih =>
    cases b with
    | nil => simp [eval,digit_xor h2,ih [] (by simp),digit]
    | cons j js =>
      simp only [OTP.xorWord_cons,List.headD_cons,List.tail_cons,eval,digit_xor h2]
      rw [ih js (by simpa using h)]
      ring
theorem eval_mask (x : F) : eval x mask = x^7 + x^2 + x + 1 := by simp [mask,eval,digit]; ring

theorem eval_shift (h2 : (1 : F)+1=0) (x : F) (hx : x^128 = x^7+x^2+x+1) (a : W) (ha : a.length=128) :
    eval x (shift a) = x * eval x a := by
  let low := a.take 127
  have hl : low.length = 127 := by simp [low,ha]
  have hd : (a.drop 127).length = 1 := by simp [ha]
  obtain ⟨b,hb⟩ := List.length_eq_one_iff.mp hd
  have ha' : a = low ++ [b] := by rw [← hb]; exact (List.take_append_drop ..).symm
  have hval : eval x a = eval x low + x^127*digit b := by
    calc _ = eval x (low++[b]) := congrArg (eval x) ha'
         _ = _ := by rw [eval_append,hl]; simp [eval]
  simp only [shift,hb,List.headD_cons]
  change eval x (if b then OTP.xorWord (false::low) mask else false::low) = _
  rw [hval]
  cases b
  · simp [eval,digit]
  · change eval x (OTP.xorWord (false::low) mask) = x*(eval x low+x^127*1)
    rw [eval_xor h2 x (false::low) mask (by simp [hl,mask]),eval_mask]
    simp only [eval,digit,Bool.false_eq_true,ite_false,zero_add]
    linear_combination -hx

theorem eval_multiply (h2 : (1 : F)+1=0) (x : F) (hx : x^128=x^7+x^2+x+1) (a b acc : W)
    (ha : a.length=128) (hc : acc.length=128) :
    eval x (multiply a b acc) = eval x acc + eval x a * eval x b := by
  induction b generalizing a acc with
  | nil => simp [multiply,eval]
  | cons i is ih =>
    rw [multiply,ih _ _ (shift_length _ ha) (by cases i <;> simp [hc]),eval_shift h2 x hx _ ha]
    cases i <;> simp [eval,digit,eval_xor h2 x acc a (by omega)] <;> ring

theorem eval_product (h2 : (1 : F)+1=0) (x : F) (hx : x^128=x^7+x^2+x+1) (a b : W) (ha : a.length=128) :
    eval x (product a b) = eval x a * eval x b := by
  rw [product,eval_multiply h2 x hx _ _ _ ha (List.length_replicate ..),eval_zeros,zero_add]

end Foundations.GaloisBinary
