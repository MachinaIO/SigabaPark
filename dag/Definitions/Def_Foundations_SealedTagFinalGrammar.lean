import Definitions.Def_Foundations_SealedTagReplayTerminal
import Definitions.Def_Foundations_GaloisRoundPacket

/-! Recognize the complete candidate wire and protect its payload, pad and replay-search arguments. -/
namespace Foundations.SealedTagFinalGrammar
open SigabaNeo Cslib Turing Tape Tape.Prog GlueP GGMHM ElGamalM EtMR MultiTapeTM HashSignS
open SealedTagOneSignature (W)
def forms (v n t : ℕ) := ((List.range (n+1)).filter (fun d => t≤d)).map (OneAssociatedDenial.pat v)
def valid (v n t : ℕ) (q : W) := (forms v n t).any (fun pat => RejectionAdmission.acceptsPattern pat q)
theorem grammar (v n t : ℕ) (q : W) : valid v n t q=true ↔
    ∃ iv u,decodeArgs 2 q=some [iv,u] ∧ iv.length=v ∧ t≤u.length ∧ u.length≤n := by
  simp only [valid,forms,List.any_eq_true,List.mem_map,List.mem_filter,List.mem_range,decide_eq_true_eq]
  constructor
  · rintro ⟨_,⟨d,⟨hd,ht⟩,rfl⟩,ok⟩
    obtain ⟨iv,u,hi,hu,rfl⟩ := (OneAssociatedDenial.grammar ..).mp ok
    exact ⟨iv,u,EtM.decodeArgs_pair ..,hi,by omega,by omega⟩
  · rintro ⟨iv,u,h,hi,ht,hn⟩
    exact ⟨_,⟨u.length,⟨by omega,ht⟩,rfl⟩,(OneAssociatedDenial.grammar ..).mpr ⟨iv,u,hi,rfl,(EtM.decodeArgs_some h).2.symm⟩⟩
def body (D : ℕ) : Prog 42 := .prim (.copy 4 41) ⨾ .prim (.clear 41) ⨾ .prim (.copy 5 2) ⨾
  rdN 6 5 39 (D+1) ⨾ rdN 7 5 39 (D+1) ⨾ frmL 8 D [2,3] ⨾ frmL 9 D [7,1] ⨾ frmL 41 (4*D+4) [8,9,4]
def chunk (D v n t : ℕ) : Prog 42 := .prim (.copy 39 2) ⨾ OneAssociatedHostGate.scan (forms v n t) ⨾ .prim (.clear 39) ⨾ body D
noncomputable def machine (D v n t : ℕ) := parseM [1,2,3] (chunk D v n t) (D+1) (6*D+3)
theorem shape (D v n t : ℕ) : (chunk D v n t).LoopFree ∧ (chunk D v n t).CoinFree := by
  have scan := OneAssociatedHostGate.shape (forms v n t)
  refine ⟨⟨trivial,scan.1,trivial,trivial,trivial,trivial,lf_rdN ..,lf_rdN ..,lf_frmL ..,lf_frmL ..,lf_frmL ..⟩,?_⟩
  simp only [chunk,body,CoinFree,coinFreeB,Bool.and_eq_true_iff]
  exact ⟨trivial,scan.2,trivial,trivial,trivial,trivial,cf_rdN ..,cf_rdN ..,cf_frmL ..,cf_frmL ..,cf_frmL ..⟩
theorem prepared (D v n t : ℕ) (pad q log : W) (hp : pad.length≤D) (hq : q.length≤D) (hl : log.length≤D) :
    (machine D v n t).run (encodeTuple [pad,q,log])=PMF.pure (encodeTuple [encodeTuple [q,log],
      encodeTuple [GaloisRoundPacket.ad q,pad],EtMM.flagW (valid v n t q)]) := by
  rw [machine,run_parseM _ (by unfold Reserved;decide) _ (shape ..).1 (shape ..).2 _ _ _ rfl
    (by simp;omega) (by simp [GGM.length_encodeTuple'];omega)]
  let a := (Prim.copy (39:Fin 42) 2).apply (ld [1,2,3] [pad,q,log])
  let z := (OneAssociatedHostGate.scan (forms v n t)).run a
  let s := (Prim.clear (39:Fin 42)).apply z
  have g := OneAssociatedHostGate.law (forms v n t) a
  have flag : s 41=EtMM.flagW (valid v n t q) := by simpa [s,z,a,ld,updApp,Prim.apply,valid] using g.1
  have len : (s 41).length≤1 := by rw [flag];cases valid v n t q <;> decide
  have keep (i : Fin 42) (h : i≠30) (j : i≠41) (k : i≠39) : s i=(ld [1,2,3] [pad,q,log]) i := by
    simp only [s,Prim.apply,Function.update_of_ne k]
    exact (g.2 i h j).trans (by simp [a,Prim.apply,k])
  have e₁ : s 1=pad := keep _ (by decide) (by decide) (by decide)
  have e₂ : s 2=q := keep _ (by decide) (by decide) (by decide)
  have e₃ : s 3=log := keep _ (by decide) (by decide) (by decide)
  have z₆ : s 6=[] := keep _ (by decide) (by decide) (by decide)
  have z₇ : s 7=[] := keep _ (by decide) (by decide) (by decide)
  have z₈ : s 8=[] := keep _ (by decide) (by decide) (by decide)
  have z₉ : s 9=[] := keep _ (by decide) (by decide) (by decide)
  have z₃₉ : s 39=[] := by simp [s,Prim.apply]
  have r := MultiTapeTM.length_dropFrame_le q
  have m := GaloisRoundPacket.size (dropFrame q)
  change (unframe (dropFrame q)).length≤_ at m
  apply congrArg PMF.pure
  change (body D).run s 41=_
  rw [body,run_seq,run_prim,run_seq,run_prim,run_seq,run_prim,run_seq,
    run_rdN_gen (by decide : (6:Fin 42)≠5) (by decide) (by decide) _ _ (by simp [Prim.apply,z₃₉]) (by simp [Prim.apply,e₂];omega),
    run_seq,run_rdN_gen (by decide : (7:Fin 42)≠5) (by decide) (by decide) _ _ (by simp [Prim.apply,z₃₉]) (by simp [Prim.apply,e₂];omega),
    run_seq,run_frmL_full 8 D [2,3] _ (by decide) (by decide) (by simp [Prim.apply,e₂,e₃,hq,hl]),
    run_seq,run_frmL_full 9 D [7,1] _ (by decide) (by decide) (by simp [Prim.apply,clrL,e₁,e₂,z₇,hp];omega),
    run_frmL_full 41 (4*D+4) [8,9,4] _ (by decide) (by decide) (by simp [Prim.apply,clrL,e₁,e₂,e₃,z₆,z₇,z₈,z₉,GGM.length_encodeTuple'];omega)]
  simp [Prim.apply,clrL,e₁,e₂,e₃,z₆,z₇,z₈,z₉,flag,GaloisRoundPacket.ad,GaloisRoundPacket.field,GaloisRoundPacket.rest]
end Foundations.SealedTagFinalGrammar
