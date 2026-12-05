import Definitions.Def_Foundations_Impl_GenericThresholdDec_Wires
import Definitions.Def_Foundations_StreamCipher_Handler

/-! # Validate the associated data on a base decryption result -/
namespace Foundations.GenericThresholdDec.Authenticate
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Turing MultiTapeTM ElGamalM GlueP GGMHM
open GenericThresholdSig (Word)

private theorem unframeLen : ∀ w : Word, (unframe w).length ≤ w.length
  | true :: _ :: v => by simp only [unframe,List.length_cons]; have h := unframeLen v; omega
  | [] | [true] | false :: _ => by simp [unframe]

def msg (x : Word) := unframe (dropFrame x)

theorem untag_true (d x : Word) : untag d (true::x) =
    if x = encodeTuple [d,msg x] then true::msg x else [] := by
  classical
  by_cases h : ∃ a m : Word, x = encodeTuple [a,m]
  · obtain ⟨a,m,rfl⟩ := h
    have hm : msg (encodeTuple [a,m]) = m := by simp [msg,encodeTuple_cons]
    have eq : encodeTuple [a,m] = encodeTuple [d,m] ↔ a=d := by
      constructor
      · intro he; simpa using encodeTuple_injective he
      · rintro rfl; rfl
    simp [untag,StreamCipher.Handler.decodeArgs_two,hm,eq]
  · rw [if_neg (fun he => h ⟨_,_,he⟩)]
    change (match decodeArgs 2 x with | some [a,m] => if a = d then true :: m else [] | _ => []) = []
    split
    · next a m he => exact False.elim (h ⟨a,m,(StreamCipher.Handler.decodeArgs_eq_some he).symm⟩)
    · rfl

def reject : Prog 42 := putW 41 (encodeTuple [[]])
def accept (H : ℕ) : Prog 42 := putW 15 [true] ⨾ mvL 15 9 H ⨾ frmN 41 15 (H+1)
def check (H : ℕ) : Prog 42 := .prim (.tail 1) ⨾ .prim (.copy 7 1) ⨾ rdN 8 1 39 (H+1) ⨾ rdN 9 1 39 (H+1) ⨾
  .prim (.copy 11 9) ⨾ frmL 10 H [2,11] ⨾ .prim (.eq 7 10 12) ⨾ .ifBit 12 (accept H) reject
def core (H : ℕ) : Prog 42 := .ifBit 1 (check H) reject
noncomputable def machine (H : ℕ) := parseM [1,2] (core H) (H+1) (4*H+2)

theorem shape (H : ℕ) : (core H).LoopFree ∧ (core H).CoinFree := by
  have r := coinFree_putW (41:Fin 42) (encodeTuple [[]])
  have u := coinFree_putW (15:Fin 42) [true]
  have v := cf_mvL (15:Fin 42) 9 H
  have f := cf_frmN (41:Fin 42) 15 (H+1)
  have a := cf_rdN (8:Fin 42) 1 39 (H+1)
  have b := cf_rdN (9:Fin 42) 1 39 (H+1)
  have c := cf_frmL 10 H [2,11]
  constructor
  · exact ⟨⟨trivial,trivial,lf_rdN ..,lf_rdN ..,trivial,lf_frmL ..,trivial,⟨loopFree_putW ..,lf_mvL ..,lf_frmN ..⟩,loopFree_putW ..⟩,loopFree_putW ..⟩
  · simp only [Prog.CoinFree] at *
    simp [core,check,accept,reject,Prog.coinFreeB, *]

theorem run_machine (H : ℕ) (d out : Word) (hd : d.length ≤ H) (ho : out.length ≤ H) :
    (machine H).run (encodeTuple [out,d]) = PMF.pure (encodeTuple [untag d out]) := by
  rw [machine,run_parseM [1,2] (by unfold Reserved; decide) _ (shape ..).1 (shape ..).2 _ _ [out,d] rfl
    (by intro w hw; simp at hw; rcases hw with rfl | rfl <;> omega) (by simp [GGM.length_encodeTuple']; omega)]
  cases out with
  | nil => simp [core,run_ifBit,SigabaNeo.Tape.hd,ld,updApp,reject,run_putW,untag]
  | cons flag x =>
    cases flag with
    | false => simp [core,run_ifBit,SigabaNeo.Tape.hd,ld,updApp,reject,run_putW,untag]
    | true =>
      simp only [List.length_cons] at ho
      have foldMsg : unframe (dropFrame x) = msg x := rfl
      have hl := HashSignS.length_dropFrame_le x
      have hm' : (msg x).length ≤ H := (unframeLen _).trans (hl.trans (by omega))
      rw [core,run_ifBit,if_pos (by simp [ld,updApp,SigabaNeo.Tape.hd])]
      simp only [check,run_seq,run_prim,Prim.apply]
      rw [HashSignS.run_rdN_gen (o:=8) (x:=1) (d:=39) (by decide) (by decide) (by decide) _ _
        (by simp [ld,updApp]) (by simp [ld,updApp]; omega),
        HashSignS.run_rdN_gen (o:=9) (x:=1) (d:=39) (by decide) (by decide) (by decide) _ _
        (by simp [ld,updApp]) (by simp [ld,updApp]; omega)]
      rw [run_frmL_full 10 H [2,11] _ (by decide) (by decide) (by
        intro i hi; simp at hi; rcases hi with rfl|rfl <;> simp [ld,updApp,hd,foldMsg,hm'])]
      simp only [run_ifBit,untag_true]
      by_cases he : x = encodeTuple [d,msg x]
      · have hit : (x = encodeTuple [d,msg x]) = True := eq_true he
        rw [if_pos he,if_pos (by simp [SigabaNeo.Tape.hd,Function.update_apply,clrL,ld,updApp,foldMsg,hit])]
        simp only [accept,run_seq,run_putW,run_mvL (by decide : (15:Fin 42) ≠ 9)]
        rw [run_frmN (by decide) _ _ (by simp [Function.update_apply,clrL,ld,updApp,foldMsg] <;> omega)]
        simp [Function.update_apply,clrL,ld,updApp,foldMsg,List.take_of_length_le hm',encodeTuple_single]
      · simp [SigabaNeo.Tape.hd,Function.update_apply,clrL,ld,updApp,foldMsg,he,reject,run_putW]

end Foundations.GenericThresholdDec.Authenticate
