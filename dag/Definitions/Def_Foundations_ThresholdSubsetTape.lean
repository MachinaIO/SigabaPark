import Definitions.Def_Foundations_Impl_GenericThresholdSig_IndexTape
import Definitions.Def_Foundations_ThresholdForwardBoundary

/-! # A bounded setup scan that gathers the actual corrupted server shares -/
namespace Foundations.ThresholdSubsetTape
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Turing GlueP EtMR
open GenericThresholdSig (Word)
open GenericThresholdSig.IndexScan (tok scan indices)

/-- 20 holds the unconsumed suffix, 21 counts indices, 26 holds the framed shares,
and 27 records whether the challenge server occurred. -/
def registers (s : Store 42) (w : Word) (k : ℕ) (acc mark : Word) :=
  Function.update (Function.update (GenericThresholdSig.IndexScan.state s w k) 26 acc) 27 mark

def select (i j : ℕ) (key : Word) : Prog 42 :=
  .prim (.copy 20 22) ⨾ .prim (.snoc 21 true) ⨾ NumberKit.emitW 26 (MultiTapeTM.frame key) ⨾
    NumberKit.emitW 27 (if i=j then [true] else [])

def round (i j : ℕ) (key : Word) : Prog 42 :=
  .prim (.copy 22 20) ⨾ mvL 23 22 (tok i).length ⨾ putW 24 (tok i) ⨾ .prim (.eq 23 24 25) ⨾
    .ifBit 25 (select i j key) (Prog.nop 20) ⨾ clrs [22,23,24,25]

def code (j : ℕ) (keys : ℕ → Word) : List ℕ → Prog 42
  | [] => Prog.nop 20
  | i::is => round i j (keys i) ⨾ code j keys is

def marks (j : ℕ) (is : List ℕ) := is.flatMap (fun i => if i=j then [true] else [])

theorem round_run (s : Store 42) (clean : ∀ a ∈ ([22,23,24,25] : List (Fin 42)),s a=[])
    (i j k : ℕ) (w key acc mark : Word) :
    run (round i j key) (registers s w k acc mark) =
      if w.take (tok i).length=tok i then
        registers s (w.drop (tok i).length) (k+1) (acc++MultiTapeTM.frame key) (mark++(if i=j then [true] else []))
      else registers s w k acc mark := by
  have h23 := clean 23 (by decide)
  simp only [round,run_seq,run_prim,Prim.apply,run_mvL (by decide : (23:Fin 42)≠22),run_putW,run_ifBit]
  funext a
  rw [run_clrs]
  by_cases hit : w.take (tok i).length=tok i <;>
    by_cases temp : a ∈ ([22,23,24,25] : List (Fin 42)) <;>
    by_cases a=20 <;> by_cases a=21 <;> by_cases a=26 <;> by_cases a=27 <;>
    simp_all [registers,GenericThresholdSig.IndexScan.state,hd,select,run_prim,run_seq,run_nop,Prim.apply,
      Function.update_apply,unary,List.replicate_succ',NumberKit.run_emitW]
  all_goals rcases temp with rfl|rfl|rfl|rfl <;> simp_all

theorem code_run (s : Store 42) (clean : ∀ a ∈ ([22,23,24,25] : List (Fin 42)),s a=[])
    (j : ℕ) (keys : ℕ → Word) (is : List ℕ) (w : Word) (k : ℕ) (acc mark : Word) :
    run (code j keys is) (registers s w k acc mark) =
      let res := scan is w
      registers s res.2 (k+res.1.length) (acc++encodeTuple (res.1.map keys)) (mark++marks j res.1) := by
  induction is generalizing w k acc mark with
  | nil => simp [code,scan,marks,run_nop,encodeTuple_nil]
  | cons i is ih =>
    rw [code,run_seq,round_run s clean]
    by_cases h : w.take (tok i).length=tok i <;>
      simp [scan,h,ih,marks,encodeTuple_cons,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem shape (j : ℕ) (keys : ℕ → Word) (is : List ℕ) :
    (code j keys is).LoopFree ∧ (code j keys is).CoinFree := by
  induction is with
  | nil => exact ⟨trivial,rfl⟩
  | cons i is ih =>
    have a := cf_mvL (23:Fin 42) 22 (tok i).length
    have b := coinFree_putW (24:Fin 42) (tok i)
    have c := cf_clrs [22,23,24,25]
    have f := NumberKit.coinFree_emitW (26:Fin 42) (MultiTapeTM.frame (keys i))
    have g := NumberKit.coinFree_emitW (27:Fin 42) (if i=j then [true] else [])
    have hh := ih.2
    constructor
    · exact ⟨⟨trivial,lf_mvL ..,loopFree_putW ..,trivial,⟨⟨trivial,trivial,DHM.lf_emitW ..,DHM.lf_emitW ..⟩,trivial⟩,lf_clrs ..⟩,ih.1⟩
    · simp only [Prog.CoinFree] at *
      simp [code,round,select,Prog.coinFreeB,Prog.nop, *]

theorem count (n B j : ℕ) (keys : ℕ → Word) (is : List ℕ)
    (bounded : ∀ i ∈ is, i ≤ n ∧ (keys i).length ≤ B) :
    pcount (code j keys is) ≤ is.length*(10*n+2*B+48)+1 := by
  induction is with
  | nil => simp [code,Prog.nop,pcount]
  | cons i is ih =>
    obtain ⟨hi,hk⟩ := bounded i (by simp)
    have hb := ih (fun i h => bounded i (by simp [h]))
    simp only [code,round,select,pcount,Prog.nop,pcount_mvL,pcount_putW,pcount_clrs,DHM.pcount_emitW,tok,
      MultiTapeTM.length_frame,unary,List.length_replicate,List.length_cons,List.length_nil]
    rw [Nat.succ_mul]
    split <;> simp [Nat.add_mul] <;> omega

end Foundations.ThresholdSubsetTape
