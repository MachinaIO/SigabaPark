import Definitions.Def_Foundations_Impl_GenericThresholdDec_Wires
import Definitions.Def_Foundations_StreamCipher_Handler

import Definitions.Def_Foundations_SigncryptionCCAChannels
/-! # Raw sender authentication on an encrypt-then-sign PKE reply
Reframe the decoded message with the claimed sender and compare the entire
plaintext. This rejects malformed tuples, trailing fields and sender swaps. -/
namespace Foundations.SigncryptionSenderCheck
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Turing MultiTapeTM ElGamalM GlueP GGMHM
open GenericThresholdSig (Word)

private theorem unframeLen : ∀ w : Word, (unframe w).length ≤ w.length
  | true :: _ :: v => by simp only [unframe,List.length_cons]; have h := unframeLen v; omega
  | [] | [true] | false :: _ => by simp [unframe]

def msg (x : Word) := unframe x

noncomputable def opened (d : Word) : Word → Word
  | true::x => if x=encodeTuple [msg x,d] then true::msg x else [false]
  | _ => [false]

theorem canonical (p : PKE.Params) (d r : Word) :
    opened d (PKE.encResult (PKE.decodeResult p r))=PKE.encResult (SigncryptionCCAIdentity.openFor p d r) := by
  classical
  unfold SigncryptionCCAIdentity.openFor
  cases hr : PKE.decodeResult p r with
  | none => rfl
  | some x =>
    change (if x=encodeTuple [msg x,d] then true::msg x else [false])=
      PKE.encResult ((decodeArgs 2 x).bind (fun ws => match ws with
        | [m,s] => if s=d then some m else none
        | _ => none))
    by_cases canon : ∃ m s : Word,x=encodeTuple [m,s]
    · obtain ⟨m,s,rfl⟩:=canon
      have eq : encodeTuple [m,s]=encodeTuple [m,d] ↔ s=d := by
        constructor
        · intro he;simpa using encodeTuple_injective he
        · rintro rfl;rfl
      have parse : decodeArgs 2 (encodeTuple [m,s])=some [m,s]:=CPACipher.decodeArgs_encodeTuple [m,s]
      have first : msg (encodeTuple [m,s])=m := by simp [msg,encodeTuple_cons]
      rw [first,parse];by_cases same : s=d <;> simp [same,eq,PKE.encResult]
    · have bad : x≠encodeTuple [msg x,d] := fun he =>canon ⟨_,_,he⟩
      rw [if_neg bad]
      cases he : decodeArgs 2 x with
      | none => rfl
      | some ls =>
        rcases ls with _|⟨m,_|⟨s,_|⟨a,rest⟩⟩⟩ <;> first | rfl | exact False.elim (canon ⟨m,s,(StreamCipher.Handler.decodeArgs_eq_some he).symm⟩)

def reject : Prog 42 := putW 41 (encodeTuple [[false]])
def accept (H : ℕ) : Prog 42 := putW 15 [true] ⨾ mvL 15 8 H ⨾ frmN 41 15 (H+1)
def check (H : ℕ) : Prog 42 := .prim (.tail 1) ⨾ .prim (.copy 7 1) ⨾ rdN 8 1 39 (H+1) ⨾ 
  .prim (.copy 11 8) ⨾ frmL 10 H [11,2] ⨾ .prim (.eq 7 10 12) ⨾ .ifBit 12 (accept H) reject
def core (H : ℕ) : Prog 42 := .ifBit 1 (check H) reject
noncomputable def machine (H : ℕ) := parseM [1,2] (core H) (H+1) (4*H+2)

theorem shape (H : ℕ) : (core H).LoopFree ∧ (core H).CoinFree := by
  have r := coinFree_putW (41:Fin 42) (encodeTuple [[false]])
  have u := coinFree_putW (15:Fin 42) [true]
  have v := cf_mvL (15:Fin 42) 8 H
  have f := cf_frmN (41:Fin 42) 15 (H+1)
  have a := cf_rdN (8:Fin 42) 1 39 (H+1)
  have c := cf_frmL 10 H [11,2]
  constructor
  · exact ⟨⟨trivial,trivial,lf_rdN ..,trivial,lf_frmL ..,trivial,⟨loopFree_putW ..,lf_mvL ..,lf_frmN ..⟩,loopFree_putW ..⟩,loopFree_putW ..⟩
  · simp only [Prog.CoinFree] at *
    simp [core,check,accept,reject,Prog.coinFreeB, *]

theorem run_machine (H : ℕ) (d out : Word) (hd : d.length ≤ H) (ho : out.length ≤ H) :
    (machine H).run (encodeTuple [out,d]) = PMF.pure (encodeTuple [opened d out]) := by
  rw [machine,run_parseM [1,2] (by unfold Reserved; decide) _ (shape ..).1 (shape ..).2 _ _ [out,d] rfl
    (by intro w hw; simp at hw; rcases hw with rfl | rfl <;> omega) (by simp [GGM.length_encodeTuple']; omega)]
  cases out with
  | nil => simp [core,run_ifBit,SigabaNeo.Tape.hd,ld,updApp,reject,run_putW,opened]
  | cons flag x =>
    cases flag with
    | false => simp [core,run_ifBit,SigabaNeo.Tape.hd,ld,updApp,reject,run_putW,opened]
    | true =>
      simp only [List.length_cons] at ho
      have foldMsg : unframe x = msg x := rfl
      have hm' : (msg x).length ≤ H := (unframeLen _).trans (by omega)
      rw [core,run_ifBit,if_pos (by simp [ld,updApp,SigabaNeo.Tape.hd])]
      simp only [check,run_seq,run_prim,Prim.apply]
      rw [HashSignS.run_rdN_gen (o:=8) (x:=1) (d:=39) (by decide) (by decide) (by decide) _ _
        (by simp [ld,updApp]) (by simp [ld,updApp]; omega)]
      rw [run_frmL_full 10 H [11,2] _ (by decide) (by decide) (by
        intro i hi; simp at hi; rcases hi with rfl|rfl <;> simp [ld,updApp,hd,foldMsg,hm'])]
      simp only [run_ifBit,opened]
      by_cases he : x = encodeTuple [msg x,d]
      · have hit : (x = encodeTuple [msg x,d]) = True := eq_true he
        rw [if_pos he,if_pos (by simp [SigabaNeo.Tape.hd,Function.update_apply,clrL,ld,updApp,foldMsg,hit])]
        simp only [accept,run_seq,run_putW,run_mvL (by decide : (15:Fin 42) ≠ 8)]
        rw [run_frmN (by decide) _ _ (by simp [Function.update_apply,clrL,ld,updApp,foldMsg] <;> omega)]
        simp [Function.update_apply,clrL,ld,updApp,foldMsg,List.take_of_length_le hm',encodeTuple_single]
      · simp [SigabaNeo.Tape.hd,Function.update_apply,clrL,ld,updApp,foldMsg,he,reject,run_putW]

end Foundations.SigncryptionSenderCheck
