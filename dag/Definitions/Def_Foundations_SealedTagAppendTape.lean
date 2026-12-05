import Definitions.Def_Foundations_SealedTagReplayTerminal

/-! Update both serialized transcripts and the unary count of admitted
messages, including records for requests outside the selected signing trial. -/
namespace Foundations.SealedTagAppendTape
open SigabaNeo Cslib Turing Tape Tape.Prog GlueP ElGamalM GGMHM SealedTagOneSignature
open SealedTagHistorySearch (packed)
open SealedTagRecordTape (privateWord)
def tally (rs : History) := List.replicate rs.length true
def publicLog (rs : History) := encodeTuple (rs.map wire)
def state (rs : History) := encodeTuple [tally rs,packed rs,publicLog rs]
def program (B : ℕ) : Prog 42 := .prim (.copy 13 3) ⨾ frmL 8 B [4] ⨾
  appendP 8 6 B ⨾ frmL 9 B [3] ⨾ appendP 9 7 B ⨾ .prim (.cons 5 true) ⨾
  frmL 10 (4*B+2) [5,8,9] ⨾ frmL 41 (32*B+16) [13,10]
noncomputable def machine (B : ℕ) := parseM [3,4,5,6,7] (program B) (B+1) (10*B+5)
theorem shape (B : ℕ) : (program B).LoopFree ∧ (program B).CoinFree := by
  refine ⟨⟨trivial,lf_frmL ..,loopFree_appendP ..,lf_frmL ..,loopFree_appendP ..,trivial,lf_frmL ..,lf_frmL ..⟩,?_⟩
  simp only [program,CoinFree,coinFreeB,Bool.and_eq_true_iff]
  exact ⟨trivial,cf_frmL ..,coinFree_appendP ..,cf_frmL ..,coinFree_appendP ..,trivial,cf_frmL ..,cf_frmL ..⟩
theorem law (B : ℕ) (r : Row) (rs : History) (h₁ : (wire r).length≤B) (h₂ : (privateWord r).length≤B)
    (ht : rs.length≤B) (hp : (packed rs).length≤B) (hw : (publicLog rs).length≤B) :
    (machine B).run (encodeTuple [wire r,privateWord r,tally rs,packed rs,publicLog rs])=
      PMF.pure (encodeTuple [wire r,state (r::rs)]) := by
  let s := ld ([3,4,5,6,7]:List (Fin 42)) [wire r,privateWord r,tally rs,packed rs,publicLog rs]
  have lim : (tally rs).length≤B := by simpa [tally] using ht
  rw [machine,run_parseM _ (by unfold Reserved;decide) _ (shape ..).1 (shape ..).2 _ _ _ rfl
    (by simp;omega) (by rw [GGM.length_encodeTuple' [wire r,privateWord r,tally rs,packed rs,publicLog rs]];simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil];omega)]
  apply congrArg PMF.pure
  change (program B).run s 41=_
  simp only [program,run_seq,run_prim]
  rw [run_frmL_full 8 B [4] _ (by decide) (by decide) (by simp [s,ld,updApp,Prim.apply,h₂]),run_appendP (by decide : (8:Fin 42)≠6),
    run_frmL_full 9 B [3] _ (by decide) (by decide) (by simp [s,ld,updApp,Prim.apply,clrL,h₁]),run_appendP (by decide : (9:Fin 42)≠7)]
  rw [run_frmL_full 10 (4*B+2) [5,8,9] _ (by decide) (by decide) (by
    simp [s,ld,updApp,Prim.apply,clrL,encodeTuple_cons,encodeTuple_nil,length_frame,List.take_of_length_le hp,List.take_of_length_le hw];omega)]
  rw [run_frmL_full 41 (32*B+16) [13,10] _ (by decide) (by decide) (by
    simp [s,ld,updApp,Prim.apply,clrL,encodeTuple_cons,encodeTuple_nil,length_frame,List.take_of_length_le hp,List.take_of_length_le hw];omega)]
  simp [s,ld,updApp,Prim.apply,clrL,encodeTuple_cons,encodeTuple_nil,state,tally,packed,publicLog,List.replicate_succ,
    List.take_of_length_le hp,List.take_of_length_le hw]
  simp [List.take_of_length_le (show (encodeTuple (rs.map privateWord)).length≤B from hp),List.take_of_length_le (show (encodeTuple (rs.map wire)).length≤B from hw)]
theorem cost : ∃ K : ℕ,K=KM*1024^2 ∧ ∀ B,(machine B).cost≤K*(B+1)^2 := by
  refine ⟨_,rfl,fun B => ?_⟩
  apply (cost_parseM_le _ (shape ..).1 _ _).trans
  rw [Nat.mul_assoc,←Nat.mul_pow];apply Nat.mul_le_mul_left;apply Nat.pow_le_pow_left
  simp [program,pcount,pcount_frmL,pcount_appendP];omega
end Foundations.SealedTagAppendTape
