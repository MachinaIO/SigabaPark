import Definitions.Def_Foundations_CMACSeedFibres

/-! # At most two preimages for the XOR of a block with its CMAC double
Knowing the leading bit selects the feedback branch; successive output bits
then recover every remaining input bit. This applies to every odd feedback word. -/
namespace Foundations.CMACShiftFibre
open SigabaNeo Cslib EncodedPRF PrefixCBCExpansion HashComposeMachineView
def mix (b : Bool) (xs r : W) := OTP.xorWord (b::xs) (OTP.xorWord (xs++[false]) r)
theorem recover (b : Bool) (xs ys r : W) (len : xs.length=ys.length)
    (h : mix b xs r=mix b ys r) : xs=ys := by
  induction xs generalizing b ys r with
  | nil => exact (List.length_eq_zero_iff.mp len.symm).symm
  | cons a xs ih =>
    cases ys with
    | nil => simp at len
    | cons c ys =>
      have head := congrArg (List.headD · false) h
      simp only [mix,List.cons_append,OTP.xorWord_cons,List.headD_cons] at head
      have eq : a=c := by
        cases b <;> cases a <;> cases c <;> cases hr : r.headD false <;> simp_all
      subst c
      have tail := congrArg List.tail h
      simp only [mix,List.cons_append,OTP.xorWord_cons,List.tail_cons] at tail
      exact congrArg (List.cons a) (ih a ys r.tail (by simpa using len) tail)

def shift {n : ℕ} (r : W) (s : Block n) := s+CMACMaskPermutation.mask r s
theorem fibre {n : ℕ} (r : W) (hr : r.length+1=n) (v : Block n) :
    (Finset.univ.filter (fun s => shift r s=v)).card≤2 := by
  classical
  let head := fun s : Block n => (PRF.funWord s).headD false
  have bound : (Finset.univ.filter (fun s => shift r s=v)).card≤(Finset.univ : Finset Bool).card := by
    apply Finset.card_le_card_of_injOn head (fun _ _ => Finset.mem_univ _)
    intro x hx y hy same
    have he := (Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm
    have z := congrArg PRF.funWord he
    simp only [shift,←IndexedParityTape.xor,CMACMaskPermutation.inverse_image r hr] at z
    have nx := PRF.funWord_length x
    have ny := PRF.funWord_length y
    have raw : PRF.funWord x=PRF.funWord y := by
      cases ex : PRF.funWord x with
      | nil => rw [ex] at nx;simp at nx;omega
      | cons a xs =>
        cases ey : PRF.funWord y with
        | nil => rw [ey] at ny;simp at ny;omega
        | cons b ys =>
          have ab : a=b := by simpa [head,ex,ey] using same
          subst b
          have l : xs.length=ys.length := by rw [ex] at nx;rw [ey] at ny;simp only [List.length_cons] at nx ny;omega
          have empty (v : W) : OTP.xorWord v []=v := by induction v <;> simp_all
          rw [ex,ey] at z
          cases a with
          | false =>
            change OTP.xorWord (false::xs) (xs++[false])=OTP.xorWord (false::ys) (ys++[false]) at z
            exact congrArg (List.cons false) (recover false xs ys [] l (by simpa only [mix,empty] using z))
          | true => exact congrArg (List.cons true) (recover true xs ys (r++[true]) l z)
    simpa only [PRF.wordFun_funWord] using congrArg (PRF.wordFun n) raw
  simpa using bound
end Foundations.CMACShiftFibre
