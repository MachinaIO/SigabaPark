import Definitions.Def_Foundations_GaloisBinary
import Definitions.Def_Foundations_GlueP_Bounded

namespace Foundations.GaloisMultiplyTape
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog GaloisBinary GlueP ElGamalM GGMHM
def advance : Prog 42 :=
  putW 3 [false] ⨾ mvL 3 1 127 ⨾ .ifBit 1 (.prim (.carry OTP.xorOp 3 4)) (Prog.nop 3) ⨾ .prim (.copy 1 3)
def step : Prog 42 :=
  .ifBit 2 (.prim (.carry OTP.xorOp 41 1)) (Prog.nop 41) ⨾ .prim (.tail 2) ⨾ advance
def program (n : ℕ) := putW (4 : Fin 42) mask ⨾ putW 41 (List.replicate 128 false) ⨾ rep 41 step n
noncomputable def machine (n : ℕ) := parseM [1,2] (program n) 129 514

theorem advance_run (s : Store 42) (hm : s 4 = mask) :
    (advance.run s) 1 = shift (s 1) ∧ (advance.run s) 2 = s 2 ∧
      (advance.run s) 41 = s 41 ∧ (advance.run s) 4 = mask := by
  simp only [advance,run_seq,run_putW,run_ifBit,run_prim]
  rw [run_mvL (by decide)]
  cases hd' : (s 1).drop 127 with
  | nil => simp [shift,hd',hd,Prim.apply,Prog.nop,hm]
  | cons b bs => cases b <;> simp [shift,hd',hd,Prim.apply,Prog.nop,hm,OTP.xorWord]

theorem step_run (s : Store 42) (b : Bool) (bs : W) (h : s 2 = b::bs) (hm : s 4=mask) :
    (step.run s) 1 = shift (s 1) ∧ (step.run s) 2=bs ∧
    (step.run s) 41 = (if b then OTP.xorWord (s 41) (s 1) else s 41) ∧ (step.run s) 4=mask := by
  cases b <;> simp only [step,run_seq,run_ifBit,h,hd,List.head?_cons,run_prim,Prim.apply,
    Prog.nop,Bool.false_eq_true,if_false,if_true]
  · simpa [h] using advance_run (Function.update s 2 bs) (by simp [hm])
  · simpa [h,OTP.xorWord] using advance_run
      (Function.update (Function.update s 41 (OTP.xorWord (s 41) (s 1))) 2 bs) (by simp [hm])

theorem run_loop (bs : W) (s : Store 42) (h : s 2=bs) (hm : s 4=mask) :
    (rep 41 step bs.length).run s 41 = multiply (s 1) bs (s 41) := by
  induction bs generalizing s with
  | nil => rfl
  | cons b bs ih =>
    obtain ⟨ha,hb,hc,hm'⟩ := step_run s b bs h hm
    rw [List.length_cons,rep,run_seq,ih _ hb hm',ha,hc,multiply]

theorem shape (n : ℕ) : (program n).LoopFree ∧ (program n).CoinFree := by
  have la : advance.LoopFree := ⟨loopFree_putW ..,lf_mvL ..,⟨trivial,trivial⟩,trivial⟩
  have ca : advance.CoinFree := by
    simp only [advance,Prog.CoinFree,Prog.coinFreeB,Bool.and_eq_true_iff]
    exact ⟨coinFree_putW ..,cf_mvL ..,⟨trivial,rfl⟩,trivial⟩
  have ls : step.LoopFree := ⟨⟨trivial,trivial⟩,trivial,la⟩
  have cs : step.CoinFree := by
    simp only [step,Prog.CoinFree,Prog.coinFreeB,Bool.and_eq_true_iff]
    exact ⟨⟨trivial,rfl⟩,trivial,ca⟩
  refine ⟨⟨loopFree_putW ..,loopFree_putW ..,lf_rep _ ls _⟩,?_⟩
  simp only [program,Prog.CoinFree,Prog.coinFreeB,Bool.and_eq_true_iff]
  exact ⟨coinFree_putW ..,coinFree_putW ..,cf_rep _ cs _⟩

theorem law (a b : W) (ha : a.length=128) (hb : b.length ≤ 128) :
    (machine b.length).run (encodeTuple [a,b]) = PMF.pure (product a b) := by
  rw [machine,run_parseM _ (by unfold Reserved; decide) _ (shape _).1 (shape _).2 _ _ _ rfl
    (by intro z hz; simp at hz; rcases hz with rfl|rfl <;> omega)
    (by simp [GGM.length_encodeTuple',ha]; omega)]
  apply congrArg PMF.pure
  simp only [program,run_seq,run_putW]
  rw [run_loop b _ (by simp [ld,updApp]) (by simp)]
  simp [product,ld,updApp,hb]

theorem cost : (machine 128).cost ≤ GGMHM.KM * 38000^2 := by
  apply (cost_parseM_le [1,2] (shape _).1 _ _).trans
  apply Nat.mul_le_mul_left; apply Nat.pow_le_pow_left
  simp [program,step,advance,pcount,pcount_putW,pcount_rep,pcount_mvL,mask,Prog.nop]

end Foundations.GaloisMultiplyTape
