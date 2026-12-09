import Definitions.Def_Foundations_SaltedHandlerCost
import Definitions.Def_Foundations_NonceSealTape

/-! # Raw commitment routing for the salted TCR adversary

The private schedule has one bit per legal signing query. A selected query
sends its original message. Every other call uses a word longer than all legal
messages, including when the empty word itself is legal. Malformed queries
preserve the schedule. The reply packet retains the two decision flags. -/
namespace Foundations.SaltedCommitTape
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing EtMM EtMR ElGamalM GGMHM GlueP
open NumberKit
open NonceSealTape (W width)
def dummy (p : TCRHash.Params) : W := List.replicate (maxL p.msgLens+1) false
theorem invalid (p : TCRHash.Params) : ¬ TCRHash.IsMsg p (dummy p) := by
  intro h
  have := le_maxL p.msgLens h
  simp [dummy] at this

def takeSlot : Prog 42 := .ifBit 1 (.prim (.copy 3 16) ⨾ .prim (.snoc 4 true)) (.nop 4) ⨾ .prim (.tail 1)
noncomputable def code (p : TCRHash.Params) (N : ℕ) : Prog 42 :=
  msgChk p.msgLens.toList ⨾ emitW 3 (dummy p) ⨾ .ifBit 28 takeSlot (.nop 4) ⨾ frmL 41 (width N) [3,4,28,1,16]
noncomputable def machine (p : TCRHash.Params) (N : ℕ) := parseM [1,16] (code p N) (width N) (width N)
def packet (p : TCRHash.Params) (s q : W) :=
  let ok := decide (TCRHash.IsMsg p q)
  let take := ok && s.headD false
  encodeTuple [if take then q else dummy p,EtMM.flagW take,EtMM.flagW ok,if ok then s.tail else s,q]

theorem shape (p : TCRHash.Params) (N : ℕ) : (code p N).LoopFree ∧ (code p N).CoinFree := by
  have lt : takeSlot.LoopFree := ⟨⟨⟨trivial,trivial⟩,trivial⟩,trivial⟩
  refine ⟨⟨lf_msgChk _,DHM.lf_emitW ..,⟨lt,trivial⟩,lf_frmL ..⟩,?_⟩
  have h₁ := cf_msgChk p.msgLens.toList
  have h₂ := coinFree_emitW (3 : Fin 42) (dummy p)
  have h₃ := cf_frmL (41 : Fin 42) (width N) [3,4,28,1,16]
  simp_all [code,takeSlot,Prog.nop,CoinFree,coinFreeB]

theorem law (p : TCRHash.Params) (N : ℕ) (s q : W) (hs : s.length≤N) (hq : q.length≤N)
    (hd : (dummy p).length≤N) :
    (machine p N).run (encodeTuple [s,q])=PMF.pure (packet p s q) := by
  rw [machine,run_parseM _ (by unfold Reserved;decide) _ (shape p N).1 (shape p N).2 _ _ _ rfl
    (by intro w hw;simp at hw;rcases hw with rfl|rfl <;> simp [width] <;> omega)
    (by simp [GGM.length_encodeTuple',width];omega)]
  let v := ld ([1,16] : List (Fin 42)) [s,q]
  let t := (msgChk p.msgLens.toList).run v
  obtain ⟨h,_,rest⟩ := run_msgChk p.msgLens.toList v false (by rfl) (by rfl)
  have flag : t 28=EtMM.flagW (decide (TCRHash.IsMsg p q)) := by
    by_cases yes : TCRHash.IsMsg p q
    · have hh : q.length∈p.msgLens := yes
      simpa [t,v,ld,updApp,yes,hh] using h
    · have hh : q.length∉p.msgLens := yes
      simpa [t,v,ld,updApp,yes,hh] using h
  have keep (i : Fin 42) (a : i≠25) (b : i≠26) (c : i≠27) (d : i≠28) : t i=v i := rest i a b c d
  have s1 : t 1=s := keep 1 (by decide) (by decide) (by decide) (by decide)
  have s3 : t 3=[] := keep 3 (by decide) (by decide) (by decide) (by decide)
  have s4 : t 4=[] := keep 4 (by decide) (by decide) (by decide) (by decide)
  have s16 : t 16=q := keep 16 (by decide) (by decide) (by decide) (by decide)
  have s41 : t 41=[] := keep 41 (by decide) (by decide) (by decide) (by decide)
  have head : Tape.hd s=s.headD false := by cases s <;> rfl
  congr 1
  change ((code p N).run v) 41 = _
  simp only [code,run_seq,run_emitW]
  change ((.ifBit 28 takeSlot (.nop 4) ⨾ frmL 41 (width N) [3,4,28,1,16] : Prog 42).run (Function.update t 3 (t 3 ++ dummy p))) 41 = _
  by_cases ok : TCRHash.IsMsg p q <;> cases ss : s.headD false
  all_goals
    have sx := ss
    rw [List.headD_eq_head?_getD] at sx
    simp only [run_ifBit,run_seq,takeSlot,Prog.nop,run_prim,Prim.apply,Function.update_apply,
      Function.update_self,Function.update_of_ne,flag,s1,s3,s4,s16,EtMM.hd_flagW,ok,decide_true,decide_false,
      List.nil_append,hd,head,ss,sx,reduceCtorEq,ite_true,ite_false] <;> norm_num
    rw [run_frmL_full _ _ _ _ (by decide) (by decide) (by
      intro i hi;simp at hi;rcases hi with rfl|rfl|rfl|rfl|rfl <;>
      simp [Function.update_apply,s1,s3,s4,s16,s41,flag,ok,EtMM.flagW,head,ss,sx,width,List.length_tail] <;> omega)]
    simp [packet,clrL,Function.update_apply,s1,s3,s4,s16,s41,flag,ok,EtMM.flagW,head,ss,sx]
theorem cost (p : TCRHash.Params) (N : ℕ) :
    (machine p N).cost ≤ KM*(64*(width N+1)+(p.msgLens.toList.map (·+11)).sum+(dummy p).length+50)^2 := by
  apply (cost_parseM_le [1,16] (shape p N).1 _ _).trans
  apply Nat.mul_le_mul_left;apply Nat.pow_le_pow_left
  simp [code,takeSlot,Prog.nop,pcount,pcount_msgChk,DHM.pcount_emitW,pcount_frmL];omega
end Foundations.SaltedCommitTape
