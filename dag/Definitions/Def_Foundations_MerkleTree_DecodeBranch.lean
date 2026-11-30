import Definitions.Def_Foundations_MerkleTree_DecodeShape
import Definitions.Def_Foundations_MerkleTree_DiffP

/-! # Building the Merkle collision-extraction interpreter input
On a recognized collision word the branch frames each item, splices the two
already-framed sibling sequences, and appends the public climb instruction word.
-/
namespace Foundations.MerkleTree.MTP
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing MTS MTL MTQ GGMHM GlueP ElGamalM

def sched (q : Params) (j : ℕ) := opsW (opsC j q.depth ++ opsC j q.depth)
def cap (q : Params) := outBound q + tabB q + 5
def asm (n : ℕ) (ops : List Bool) : Prog 42 :=
  frmN 7 3 n ⨾ mvL 7 4 n ⨾ frmN 7 5 n ⨾ mvL 7 6 n ⨾
    putW 8 ops ⨾ putW 9 [true] ⨾ frmL 41 n [7,10,8,9]

def fields : List (Fin 42) := [1,2,3,4,5,6]
def goodBranch (q : Params) (j : ℕ) := parseP fields (asm (cap q) (sched q j)) (cap q)

theorem lf_asm (n : ℕ) (ops : List Bool) : (asm n ops).LoopFree :=
  ⟨lf_frmN ..,lf_mvL ..,lf_frmN ..,lf_mvL ..,loopFree_putW ..,loopFree_putW ..,lf_frmL ..⟩
theorem cf_asm (n : ℕ) (ops : List Bool) : (asm n ops).CoinFree := by
  have a := cf_frmN (7 : Fin 42) 3 n; have b := cf_mvL (7 : Fin 42) 4 n
  have c := cf_frmN (7 : Fin 42) 5 n; have d := cf_mvL (7 : Fin 42) 6 n
  have e := coinFree_putW (8 : Fin 42) ops; have f := coinFree_putW (9 : Fin 42) [true]
  have g := cf_frmL 41 n [7,10,8,9]
  simp only [Prog.CoinFree] at *; simp [asm,Prog.coinFreeB, *]

theorem cf_good (q : Params) (j : ℕ) : (goodBranch q j).CoinFree := by
  have h := cf_rdL (0 : Fin 42) 39 (cap q) fields
  have h' := cf_asm (cap q) (sched q j)
  simp only [Prog.CoinFree] at *; simp [goodBranch,parseP,Prog.coinFreeB, *]

theorem sched_len (q : Params) (j : ℕ) : (sched q j).length = 2*nOps q := by
  simp [sched,length_opsW,opsC,length_opsS,nOps]; ring

theorem asm_law (n : ℕ) (ops x a x' b : List Bool) (s : Store 42)
    (h3 : s 3=x) (h4 : s 4=a) (h5 : s 5=x') (h6 : s 6=b) (h7 : s 7=[]) (h10 : s 10=[]) (h41 : s 41=[])
    (hn : (MultiTapeTM.frame x ++ a ++ MultiTapeTM.frame x' ++ b).length ≤ n)
    (ho : ops.length ≤ n) (h1 : 1 ≤ n) :
    run (asm n ops) s 41 = encodeTuple [MultiTapeTM.frame x ++ a ++ MultiTapeTM.frame x' ++ b,[],ops,[true]] := by
  have H := hn
  simp only [List.length_append,Prog.length_frame] at H
  rw [asm,run_seq,run_frmN (by decide) n _ (by rw [h3]; omega),run_seq,run_mvL (by decide),
    run_seq,run_frmN (by decide) n _ (by simp [Function.update_apply,h5]; omega),run_seq,run_mvL (by decide),
    run_seq,run_putW,run_seq,run_putW]
  have ha : a.length ≤ n := by omega
  have hb : b.length ≤ n := by omega
  rw [run_frmL 41 n [7,10,8,9] _ (by decide) (by decide) (by
    intro t ht; simp at ht; rcases ht with rfl|rfl|rfl|rfl <;>
      simp [Function.update_apply,h3,h4,h5,h6,h7,h10,ha,hb,ho,h1,List.take_of_length_le] <;> omega)]
  simp [Function.update_apply,h3,h4,h5,h6,h7,h10,h41,List.take_of_length_le ha,List.take_of_length_le hb]

theorem run_good (q : Params) (j : ℕ) (hj : j < 2^q.depth) (x : List Bool)
    (hx : Pattern.fits (outPat q j) x = true) (hn : x.length ≤ outBound q) :
    run (goodBranch q j) (inputStore 0 x) 41 = tab1 q x := by
  obtain ⟨y,u,v,ss,tt,form,rfl⟩ := (match_iff q j x).1 hx
  let ws := [y,unary (j+1),u,encodeTuple ss,v,encodeTuple tt]
  have hd := pData_raw q j hj y u v ss tt form
  have hbound (w) (hw : w ∈ ws) : w.length < cap q := by
    have HH := (word_le_tuple hw).trans hn; unfold cap; omega
  have hpn : (encodeTuple ws).length ≤ outBound q := hn
  have h := run_parseM fields (by unfold fields Reserved; decide) _ (lf_asm (cap q) (sched q j))
    (cf_asm ..) (cap q) (outBound q) ws rfl hbound hpn
  rw [parseM,run_pM _ (lf_parseP fields (lf_asm ..) _) (cf_good q j) _ _ hpn] at h
  have inj {a b : List Bool} (h : PMF.pure a = PMF.pure b) : a = b := by
    have : a ∈ (PMF.pure b).support := h ▸ (PMF.mem_support_pure_iff a a).mpr rfl
    simpa using this
  have hh := inj h
  change run (goodBranch q j) (inputStore 0 (encodeTuple ws)) 41 = _ at hh
  change run (goodBranch q j) (inputStore 0 (encodeTuple ws)) 41 = _
  rw [hh,asm_law (cap q) (sched q j) u (encodeTuple ss) v (encodeTuple tt) _ (by rfl)
    (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by
      simp only [raw,encodeTuple_cons,encodeTuple_nil,List.length_append,Prog.length_frame,List.length_nil] at hn
      simp only [cap,List.length_append,Prog.length_frame]; omega)
    (by rw [sched_len]; unfold cap tabB; omega) (by unfold cap; omega)]
  simp [tab1,qd,hd,Qof,opsOf,sched,tuple_append,encodeTuple_cons,List.append_assoc]

theorem pc_good (q : Params) (j : ℕ) :
    (goodBranch q j).pcount ≤ 100*(cap q+1)+2*nOps q+50 := by
  simp [goodBranch,parseP,asm,fields,pcount,pcount_rdL,pcount_frmL,pcount_putW,
    pcount_frmN,pcount_mvL,sched_len]; omega

end Foundations.MerkleTree.MTP
