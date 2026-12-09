import Definitions.Def_Foundations_PrimeShamirTapeBudget
import Definitions.Def_Foundations_ThresholdBLSSource

/-! A polynomial-size tape selects public words according to a run-time coalition mask. -/
namespace Foundations.ThresholdBLSMaskChoice
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Turing Cslib NumberKit
abbrev W := List Bool
abbrev Entry := W × W

def prog : List Entry → Prog 20
  | [] => nop 1
  | (yes,no)::xs => .prim (.pop 0 2) ⨾ .ifBit 2 (emitW 1 yes) (emitW 1 no) ⨾ prog xs
noncomputable def machine (xs : List Entry) := (prog xs).toMachine 0 1 xs.length

def select : List Entry → W → W
  | (yes,no)::xs,b::bs => (if b then yes else no) ++ select xs bs
  | _,_ => []

theorem exec (xs : List Entry) (bs : W) (hb : bs.length=xs.length) (s : Store 20)
    (h : s 0=bs) : run (prog xs) s 1=s 1++select xs bs := by
  induction xs generalizing bs s with
  | nil => simp [prog,select]
  | cons r xs ih =>
    obtain ⟨yes,no⟩ := r
    cases bs with
    | nil => simp at hb
    | cons b bs =>
      have hl : bs.length=xs.length := by simpa using hb
      cases b <;> simp [prog,run_seq,run_ifBit,run_prim,h,hd,Prim.apply,run_emitW,
        select,ih bs hl,List.append_assoc]

theorem flags (xs : List Entry) : (prog xs).LoopFree ∧ (prog xs).CoinFree := by
  induction xs with
  | nil => exact ⟨trivial,rfl⟩
  | cons r xs ih =>
    exact ⟨⟨trivial,⟨DHM.lf_emitW ..,DHM.lf_emitW ..⟩,ih.1⟩,by
      simp only [prog,CoinFree,coinFreeB,Bool.true_and,Bool.and_eq_true]
      exact ⟨⟨coinFree_emitW ..,coinFree_emitW ..⟩,ih.2⟩⟩

theorem law (xs : List Entry) (bs : W) (h : bs.length=xs.length) :
    (machine xs).run bs=PMF.pure (select xs bs) := by
  rw [machine,run_toMachine _ (ElGamalM.wf_of_lf _ (flags xs).1) _ _ _ _ h.le,
    law_eq_run_of_coinFree _ (flags xs).2,PMF.pure_map]
  exact congrArg PMF.pure (exec xs bs h (inputStore 0 bs) (by simp [inputStore]))

def size (xs : List Entry) := (xs.map (fun r => r.1.length+r.2.length+8)).sum
theorem count (xs : List Entry) : (prog xs).pcount≤size xs+2 := by
  induction xs with
  | nil => simp [prog,size,pcount,nop]
  | cons r xs ih =>
    obtain ⟨yes,no⟩ := r
    simp [prog,pcount,DHM.pcount_emitW,size] at ih ⊢
    omega

theorem cost (xs : List Entry) :
    (machine xs).cost ≤ 1000000000000000000*(xs.length+size xs+12)^3 := by
  simpa [machine,Nat.add_assoc] using PrimeShamirTape.compiled
    (SubsetSumVerifyTape.loopFits (flags xs).1 (count xs)) xs.length 1

end Foundations.ThresholdBLSMaskChoice
