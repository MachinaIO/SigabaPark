import Definitions.Def_Foundations_GaloisVerifyPacket

/-! Extract replay keys from raw GCM requests and the actual encryption replies. -/
namespace Foundations.GaloisJournalFields
open SigabaNeo Cslib Turing Tape Tape.Prog GGMHM GlueP ElGamalM HashSignS MultiTapeTM
open GaloisRuntimeStream (W)
open GaloisRoundPacket (field rest ad msg size)
open GaloisVerifyPacket (claim)
def values (q ans log : W) := [field q,ad q,msg q,claim q,field ans,ad ans,ans,log]
def body (B : ℕ) : Prog 42 := .prim (.copy 10 1) ⨾
  rdN 4 2 39 (B+1) ⨾ rdN 5 2 39 (B+1) ⨾ rdN 6 2 39 (B+1) ⨾ rdN 7 2 39 (B+1) ⨾
  rdN 8 1 39 (B+1) ⨾ rdN 9 1 39 (B+1) ⨾ frmL 41 B [4,5,6,7,8,9,10,3]
noncomputable def machine (B : ℕ) := parseM [1,2,3] (body B) (B+1) (6*B+3)
theorem shape (B : ℕ) : (body B).LoopFree ∧ (body B).CoinFree := by
  refine ⟨⟨trivial,lf_rdN ..,lf_rdN ..,lf_rdN ..,lf_rdN ..,lf_rdN ..,lf_rdN ..,lf_frmL ..⟩,?_⟩
  simp only [body,CoinFree,coinFreeB,Bool.and_eq_true_iff]
  exact ⟨trivial,cf_rdN ..,cf_rdN ..,cf_rdN ..,cf_rdN ..,cf_rdN ..,cf_rdN ..,cf_frmL ..⟩
theorem sizes (q : W) : (field q).length≤q.length ∧ (ad q).length≤q.length ∧ (msg q).length≤q.length ∧
    (claim q).length≤q.length := by
  exact ⟨GaloisRoundPacket.size q,(GaloisRoundPacket.size _).trans (MultiTapeTM.length_dropFrame_le _),(GaloisRoundPacket.size _).trans ((MultiTapeTM.length_dropFrame_le _).trans (MultiTapeTM.length_dropFrame_le _)),
    (GaloisRoundPacket.size _).trans ((MultiTapeTM.length_dropFrame_le _).trans ((MultiTapeTM.length_dropFrame_le _).trans (MultiTapeTM.length_dropFrame_le _)))⟩
theorem fields (B : ℕ) (q ans log : W) (hq : q.length≤B) (ha : ans.length≤B) (hl : log.length≤B) :
    (machine B).run (encodeTuple [ans,q,log])=PMF.pure (encodeTuple (values q ans log)) := by
  obtain ⟨i,a,m,c⟩ := sizes q
  obtain ⟨ta,ct,_,_⟩ := sizes ans
  simp only [field,ad,msg,claim,rest] at i a m c ta ct
  have r := MultiTapeTM.length_dropFrame_le q
  have rr := MultiTapeTM.length_dropFrame_le (dropFrame q)
  have rrr := MultiTapeTM.length_dropFrame_le (dropFrame (dropFrame q))
  have ra := MultiTapeTM.length_dropFrame_le ans
  rw [machine,run_parseM _ (by unfold Reserved;decide) _ (shape ..).1 (shape ..).2 _ _ _ rfl
    (by simp;omega) (by simp [GGM.length_encodeTuple'];omega)]
  let s := ld ([1,2,3]:List (Fin 42)) [ans,q,log]
  apply congrArg PMF.pure
  change (body B).run s 41=_
  rw [body,run_seq,run_prim,
    run_seq,run_rdN_gen (by decide : (4:Fin 42)≠2) (by decide) (by decide) _ _ (by rfl) (by simp [s,ld,updApp,Prim.apply];omega),
    run_seq,run_rdN_gen (by decide : (5:Fin 42)≠2) (by decide) (by decide) _ _ (by rfl) (by simp [s,ld,updApp,Prim.apply];omega),
    run_seq,run_rdN_gen (by decide : (6:Fin 42)≠2) (by decide) (by decide) _ _ (by rfl) (by simp [s,ld,updApp,Prim.apply];omega),
    run_seq,run_rdN_gen (by decide : (7:Fin 42)≠2) (by decide) (by decide) _ _ (by rfl) (by simp [s,ld,updApp,Prim.apply];omega),
    run_seq,run_rdN_gen (by decide : (8:Fin 42)≠1) (by decide) (by decide) _ _ (by rfl) (by simp [s,ld,updApp,Prim.apply];omega),
    run_seq,run_rdN_gen (by decide : (9:Fin 42)≠1) (by decide) (by decide) _ _ (by rfl) (by simp [s,ld,updApp,Prim.apply];omega),
    run_frmL_full _ _ _ _ (by decide) (by decide) (by simp [s,ld,updApp,Prim.apply];omega)]
  simp [values,field,ad,msg,claim,rest,s,ld,updApp,Prim.apply]
end Foundations.GaloisJournalFields
