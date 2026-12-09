import Definitions.Def_Foundations_Impl_GenericThresholdSig_IndexScan

/-! # Tape program recognizing threshold index sets -/
namespace Foundations.GenericThresholdSig.IndexScan
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog GlueP EtMR

def state (s : Store 42) (w : Word) (k : ℕ) :=
  Function.update (Function.update s 20 w) 21 (unary k)

def round (i : ℕ) : Prog 42 :=
  .prim (.copy 22 20) ⨾ mvL 23 22 (tok i).length ⨾ putW 24 (tok i) ⨾ .prim (.eq 23 24 25) ⨾
    .ifBit 25 (.prim (.copy 20 22) ⨾ .prim (.snoc 21 true)) (Prog.nop 20) ⨾ clrs [22,23,24,25]

def code : List ℕ → Prog 42
  | [] => Prog.nop 20
  | i::is => round i ⨾ code is

theorem round_run (s : Store 42) (hs : ∀ j ∈ ([22,23,24,25] : List (Fin 42)), s j = [])
    (i k : ℕ) (w : Word) : run (round i) (state s w k) =
      if w.take (tok i).length = tok i then state s (w.drop (tok i).length) (k+1) else state s w k := by
  have h23 := hs 23 (by decide)
  simp only [round,run_seq,run_prim,Prim.apply,run_mvL (by decide : (23:Fin 42) ≠ 22),run_putW,run_ifBit]
  funext j
  rw [run_clrs]
  by_cases hit : w.take (tok i).length = tok i <;>
    by_cases jc : j ∈ ([22,23,24,25] : List (Fin 42)) <;>
    by_cases j=20 <;> by_cases j=21 <;>
    simp_all [state,hd,run_prim,run_seq,run_nop,Prim.apply,Function.update_apply,unary,List.replicate_succ']
  all_goals rcases jc with rfl | rfl | rfl | rfl <;> simp_all

theorem code_run (is : List ℕ) (s : Store 42)
    (hs : ∀ j ∈ ([22,23,24,25] : List (Fin 42)), s j = []) (k : ℕ) (w : Word) :
    run (code is) (state s w k) = state s (scan is w).2 (k+(scan is w).1.length) := by
  induction is generalizing w k with
  | nil => simp [code,scan,run_nop]
  | cons i is ih =>
    rw [code,run_seq,round_run s hs]
    by_cases h : w.take (tok i).length = tok i <;> simp [scan,h,ih,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

theorem shape_code (is : List ℕ) : (code is).LoopFree ∧ (code is).CoinFree := by
  induction is with
  | nil => exact ⟨trivial,rfl⟩
  | cons i is ih =>
    have a := cf_mvL (23:Fin 42) 22 (tok i).length
    have b := coinFree_putW (24:Fin 42) (tok i)
    have c := cf_clrs [22,23,24,25]
    have d := ih.2
    constructor
    · exact ⟨⟨trivial,lf_mvL ..,loopFree_putW ..,trivial,⟨⟨trivial,trivial⟩,trivial⟩,lf_clrs ..⟩,ih.1⟩
    · simp only [Prog.CoinFree] at *
      simp [code,round,Prog.coinFreeB,Prog.nop, *]

theorem count_code (n : ℕ) (is : List ℕ) (h : ∀ i ∈ is, i ≤ n) :
    pcount (code is) ≤ is.length*(10*n+40)+1 := by
  induction is with
  | nil => simp [code,Prog.nop,pcount]
  | cons i is ih =>
    have hi := h i (by simp)
    have hh := ih (fun i hi => h i (by simp [hi]))
    simp only [code,round,pcount,Prog.nop,pcount_mvL,pcount_putW,pcount_clrs,tok,Turing.MultiTapeTM.length_frame,unary,
      List.length_replicate,List.length_cons,List.length_nil]
    rw [Nat.succ_mul is.length]; omega

end Foundations.GenericThresholdSig.IndexScan
