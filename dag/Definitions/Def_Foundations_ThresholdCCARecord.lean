import Definitions.Def_Foundations_ThresholdCCAReplay
import Definitions.Def_Foundations_ThresholdCCARequest

/-! # Recording the associated data of a successful CCA challenge -/
namespace Foundations.ThresholdCCARecord
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Turing ElGamalM GGMHM GlueP GGM
open GenericThresholdSig (Word)
open GenericThresholdDecC.Hybrid (ChallengeLog)
open ThresholdCCAReplay (entry history)

def code (B : ℕ) : Prog 42 :=
  .prim (.snoc 3 true) ⨾ frmL 5 (B+1) [2,3,4] ⨾ .prim (.copy 41 1) ⨾ frmN 41 5 (2*B+5)

noncomputable def machine (B : ℕ) := parseM [1,2] (code B) (B+1) (4*B+2)

theorem shape (B : ℕ) : (code B).LoopFree ∧ (code B).CoinFree := by
  have a := cf_frmL (5:Fin 42) (B+1) [2,3,4]
  have b := cf_frmN (41:Fin 42) 5 (2*B+5)
  refine ⟨⟨trivial,lf_frmL ..,trivial,lf_frmN ..⟩,?_⟩
  simp only [CoinFree] at *
  simp [code,coinFreeB, *]

theorem append_raw (B : ℕ) (prefixWord d : Word) (hl : prefixWord.length≤B) (hd : d.length≤B) :
    (machine B).run (encodeTuple [prefixWord,d])=PMF.pure
      (prefixWord++Turing.MultiTapeTM.frame (encE (entry d))) := by
  rw [machine,run_parseM _ (by unfold Reserved;decide) _ (shape ..).1 (shape ..).2 _ _ _ rfl
    (by intro x hx;simp at hx;rcases hx with rfl|rfl <;> omega) (by
      simp only [encodeTuple_cons,encodeTuple_nil,List.length_append,List.length_nil,MultiTapeTM.length_frame];omega)]
  simp only [code,run_seq,run_prim,Prim.apply]
  rw [run_frmL_full 5 (B+1) [2,3,4] _ (by decide) (by decide) (by
    intro i hi;simp at hi;rcases hi with rfl|rfl|rfl <;> simp [ld,updApp] <;> omega),
    run_frmN (by decide : (41:Fin 42)≠5) _ _ (by simp [ld,updApp,clrL,GGM.length_encodeTuple'];omega)]
  simp [ld,updApp,clrL,entry,encE]

theorem record (B : ℕ) (log : ChallengeLog) (c d : Word) (hl : (history log).length≤B) (hd : d.length≤B) :
    (machine B).run (encodeTuple [history log,d])=PMF.pure (history (log++[(c,d)])) := by
  rw [ThresholdCCAReplay.append_record]
  exact append_raw B _ _ hl hd

theorem cost (B : ℕ) : (machine B).cost ≤ KM*(100*(B+1))^2 := by
  apply (cost_parseM_le [1,2] (shape ..).1 _ _).trans
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left
  simp [code,pcount,pcount_frmL,pcount_frmN];omega

end Foundations.ThresholdCCARecord
