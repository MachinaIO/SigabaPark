import Definitions.Def_Foundations_CMACRawParts
import Definitions.Def_Foundations_CMACRawTape

/-! # Word-level CMAC encoding agrees with the guarded prefix game -/
namespace Foundations.CMACRawBridge
open SigabaNeo Cslib EncodedPRF StandardMACPadding PrefixCBCExpansion CMACRawParts
open CMACRawTape (full code)
open SigabaNeo.Tape

theorem pad_eq (n : ℕ) (hn : 0<n) (q : List Bool) :
    pad n q = q ++ true :: List.replicate (EncodedPRFPadTape.zeros n q.length) false := by
  have h₁ := Nat.mod_add_div q.length n
  have h₂ := Nat.mod_lt q.length hn
  have h₃ := Nat.lt_mul_div_succ q.length hn
  unfold pad Prog.padW
  rw [Prog.takeD_of_le _ _ (by simp; omega)]
  have he : (n*(q.length/n+1)-1+1)-(q.length+1) = EncodedPRFPadTape.zeros n q.length := by
    simp only [Nat.mul_add,Nat.mul_one,EncodedPRFPadTape.zeros] at *; omega
  simp [List.append_assoc,he]

def raw {n : ℕ} (p : DualFinalMask.Msg (Block n)) :=
  p.2.1.flatMap PRF.funWord ++ PRF.funWord p.2.2

theorem classify (n : ℕ) (hn : 0<n) (w : List Bool) :
    let c := classes hn (readParts n hn w)
    c.1 = full n w.length ∧ raw c = if full n w.length then w else pad n w := by
  dsimp only
  have undo (x : List Bool) (hx : x.length=n) : PRF.funWord (PRF.wordFun n x) = x := by
    rw [←hx,PRF.funWord_wordFun]
  rw [readParts]
  split
  · rename_i more
    let x := w.drop n
    have ih := classify n hn x
    have addlen : w.length = x.length+n := by simp [x];omega
    have pos : 0<x.length := by simp [x];omega
    have hm : w.length%n = x.length%n := by rw [addlen,Nat.add_mod_right]
    have hf : full n w.length = full n x.length := by simp [full,hm,Nat.ne_of_gt pos,Nat.ne_of_gt (hn.trans more)]
    have hp : pad n w = w.take n ++ pad n x := by
      rw [pad_eq n hn w,pad_eq n hn x,←List.append_assoc]
      unfold EncodedPRFPadTape.zeros
      rw [hm]
      simp [x]
    have hs : classes hn (PRF.wordFun n (w.take n) :: (readParts n hn x).1,(readParts n hn x).2) =
        ((classes hn (readParts n hn x)).1,PRF.wordFun n (w.take n)::(classes hn (readParts n hn x)).2.1,
          (classes hn (readParts n hn x)).2.2) := by
      rcases readParts n hn x with ⟨a,b|b⟩ <;> rfl
    change (classes hn (_, (readParts n hn x).2)).1 = _ ∧ _
    rw [hs,hf]
    refine ⟨ih.1,?_⟩
    simp only [raw,List.flatMap_cons,List.append_assoc]
    rw [undo (w.take n) (by simp [Nat.min_eq_left more.le])]
    change w.take n ++ raw (classes hn (readParts n hn x)) = _
    rw [ih.2]
    cases h : full n x.length <;> simp [hp,x]
  · split
    · rename_i len
      simp [raw,classes,full,len,hn.ne',undo w len]
    · rename_i short
      have lt : w.length<n := by omega
      have flag : full n w.length=false := by simp [full,Nat.mod_eq_of_lt lt]
      have len : (pad n w).length=n := by simp [pad_len hn,Nat.div_eq_of_lt lt]
      simp [raw,classes,flag,undo _ len]
termination_by w.length
decreasing_by simp;omega

theorem agreement (n : ℕ) (hn : 0<n) (k : Bool → Block n) (q : List Bool) :
    code n (fun b => PRF.funWord (k b)) q =
      (DualFinalMask.enc k (classes hn (readParts n hn q))).flatMap PRF.funWord := by
  let c := classes hn (readParts n hn q)
  obtain ⟨hf,hw⟩ := classify n hn q
  change c.1 = full n q.length at hf
  change raw c = _ at hw
  have h : FinalBlockMaskTape.code (PRF.funWord (k c.1)) (raw c) =
      (DualFinalMask.enc k c).flatMap PRF.funWord := by
    rw [raw,FinalBlockMaskTape.mask_last _ _ _ (by simp [PRF.funWord_length]),IndexedParityTape.xor]
    simp [DualFinalMask.enc,DualFinalMask.key,MaskedLastPrefix.encode]
  rw [hf,hw] at h
  cases b : full n q.length <;> simpa [code,b,c] using h

end Foundations.CMACRawBridge
