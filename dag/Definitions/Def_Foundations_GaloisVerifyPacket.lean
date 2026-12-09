import Definitions.Def_Foundations_GaloisRoundPacket

/-! Prepare all primitive addresses and carry the runtime key, AD and ciphertext and submitted tag across the call. -/
namespace Foundations.GaloisVerifyPacket
open SigabaNeo Cslib Turing Tape Tape.Prog GlueP GGMHM ElGamalM HashSignS MultiTapeTM
open GaloisRuntimeStream (W)
open GaloisRoundPacket (field rest ad msg size)
def claim (q : W) := field (rest (rest (rest q)))
def saved (key q : W) := encodeTuple [key,ad q,msg q,claim q]
def layout (N : ℕ) : Prog 42 := rdN 3 2 39 (N+1) ⨾ rdN 4 2 39 (N+1) ⨾ rdN 5 2 39 (N+1) ⨾ rdN 9 2 39 (N+1) ⨾
  .prim (.copy 6 1) ⨾ frmL 7 N [1,3] ⨾ frmL 8 N [6,4,5,9] ⨾ frmL 41 (8*N+4) [7,8]
noncomputable def pack (N : ℕ) := parseM [1,2] (layout N) (N+1) (4*N+2)
theorem shape (N : ℕ) : (layout N).LoopFree ∧ (layout N).CoinFree := by
  refine ⟨⟨lf_rdN ..,lf_rdN ..,lf_rdN ..,lf_rdN ..,trivial,lf_frmL ..,lf_frmL ..,lf_frmL ..⟩,?_⟩
  simp only [layout,CoinFree,coinFreeB,Bool.and_eq_true_iff]
  exact ⟨cf_rdN ..,cf_rdN ..,cf_rdN ..,cf_rdN ..,trivial,cf_frmL ..,cf_frmL ..,cf_frmL ..⟩
theorem setup (N : ℕ) (key q : W) (hk : key.length≤N) (hq : q.length≤N) :
    (pack N).run (encodeTuple [key,q])=PMF.pure (encodeTuple [encodeTuple [key,field q],saved key q]) := by
  have r := MultiTapeTM.length_dropFrame_le q
  have rr := MultiTapeTM.length_dropFrame_le (dropFrame q)
  have iv := size q
  have a := size (dropFrame q)
  have m := size (dropFrame (dropFrame q))
  have rrr := MultiTapeTM.length_dropFrame_le (dropFrame (dropFrame q))
  have c := size (dropFrame (dropFrame (dropFrame q)))
  dsimp [field] at iv a m c
  rw [pack,run_parseM _ (by unfold Reserved;decide) _ (shape ..).1 (shape ..).2 _ _ _ rfl
    (by simp;omega) (by rw [PRFMAC.length_two];omega)]
  let s := ld ([1,2]:List (Fin 42)) [key,q]
  apply congrArg PMF.pure
  change (layout N).run s 41=_
  rw [layout,run_seq,run_rdN_gen (by decide : (3:Fin 42)≠2) (by decide) (by decide) _ s rfl (by change q.length<_;omega),
    run_seq,run_rdN_gen (by decide : (4:Fin 42)≠2) (by decide) (by decide) _ _ (by rfl) (by simp [s,ld,updApp];omega),
    run_seq,run_rdN_gen (by decide : (5:Fin 42)≠2) (by decide) (by decide) _ _ (by rfl) (by simp [s,ld,updApp];omega),
    run_seq,run_rdN_gen (by decide : (9:Fin 42)≠2) (by decide) (by decide) _ _ (by rfl) (by simp [s,ld,updApp];omega),
    run_seq,run_prim,run_seq,run_frmL_full 7 N [1,3] _ (by decide) (by decide) (by simp [s,ld,updApp,Prim.apply,hk];omega),
    run_seq,run_frmL_full 8 N [6,4,5,9] _ (by decide) (by decide) (by simp [s,ld,updApp,Prim.apply,clrL,hk];omega),
    run_frmL_full 41 (8*N+4) [7,8] _ (by decide) (by decide) (by simp [s,ld,updApp,Prim.apply,clrL,GGM.length_encodeTuple'];omega)]
  simp [field,rest,ad,msg,claim,saved,s,ld,updApp,Prim.apply,clrL]
noncomputable def machine (N B L : ℕ) := (pack N).andThenLin (Carry.onFirst (GaloisRuntimeStream.prepare B L) (32*(N+1)))
theorem law (N B L : ℕ) (key q : W) (hk : key.length≤N) (hq : q.length≤N) :
    (machine N B L).run (encodeTuple [key,q])=((GaloisRuntimeStream.prepare B L).run (encodeTuple [key,field q])).map
      (fun batch => encodeTuple [batch,saved key q]) := by
  have iv := (size q).trans hq
  have a := (size (rest q)).trans ((MultiTapeTM.length_dropFrame_le q).trans hq)
  have m := (size (rest (rest q))).trans ((MultiTapeTM.length_dropFrame_le _).trans ((MultiTapeTM.length_dropFrame_le q).trans hq))
  have c := (size (rest (rest (rest q)))).trans ((MultiTapeTM.length_dropFrame_le _).trans ((MultiTapeTM.length_dropFrame_le _).trans ((MultiTapeTM.length_dropFrame_le q).trans hq)))
  rw [machine,Machine.run_andThenLin,setup N key q hk hq,PMF.pure_bind,encodeTuple_cons,Carry.run_onFirst _ _ _ _
    (by simp [saved,ad,msg,claim,MultiTapeTM.length_frame,GGM.length_encodeTuple'];omega)]
  rfl
theorem fields (iv d m c : W) :
    field (encodeTuple [iv,d,m,c])=iv ∧ ad (encodeTuple [iv,d,m,c])=d ∧
    msg (encodeTuple [iv,d,m,c])=m ∧ claim (encodeTuple [iv,d,m,c])=c := by
  simp [field,rest,ad,msg,claim,encodeTuple_cons,encodeTuple_nil]
end Foundations.GaloisVerifyPacket
