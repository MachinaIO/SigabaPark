import Definitions.Def_Foundations_GaloisRoundPacket
import Definitions.Def_Foundations_SealedTagAppendTape

/-! Extract the attempted IV from the terminal output while retaining the actual ciphertext log. -/
namespace Foundations.SealedTagFinalRequest
open SigabaNeo Cslib Turing Tape Tape.Prog GGMHM GlueP ElGamalM HashSignS MultiTapeTM
open SealedTagOneSignature (W History)
open SealedTagAppendTape (state tally publicLog)
open SealedTagHistorySearch (packed)
def body (D : ℕ) : Prog 42 := .prim (.copy 3 2) ⨾ rdN 4 3 39 (D+1) ⨾ rdL 1 39 (D+1) [5,6,7] ⨾
  frmL 8 D [2,7] ⨾ frmL 41 (4*D+2) [4,8]
noncomputable def machine (D : ℕ) := parseM [1,2] (body D) (D+1) (4*D+2)
theorem request (D : ℕ) (q : W) (rs : History) (hq : q.length≤D) (hs : (state rs).length≤D) :
    (machine D).run (encodeTuple [state rs,q])=PMF.pure (encodeTuple [GaloisRoundPacket.field q,encodeTuple [q,publicLog rs]]) := by
  have h : (body D).LoopFree ∧ (body D).CoinFree := by
    refine ⟨⟨trivial,lf_rdN ..,lf_rdL ..,lf_frmL ..,lf_frmL ..⟩,?_⟩
    simp only [body,CoinFree,coinFreeB,Bool.and_eq_true_iff];exact ⟨trivial,cf_rdN ..,cf_rdL ..,cf_frmL ..,cf_frmL ..⟩
  have lim : (tally rs).length≤D ∧ (packed rs).length≤D ∧ (publicLog rs).length≤D := by simp [state,GGM.length_encodeTuple'] at hs;omega
  have iv := GaloisRoundPacket.size q
  change (unframe q).length≤q.length at iv
  rw [machine,run_parseM _ (by unfold Reserved;decide) _ h.1 h.2 _ _ _ rfl (by simp;omega) (by simp [GGM.length_encodeTuple'];omega)]
  let s := ld ([1,2]:List (Fin 42)) [state rs,q]
  apply congrArg PMF.pure
  change (body D).run s 41=_
  rw [body,run_seq,run_prim,run_seq,run_rdN_gen (by decide : (4:Fin 42)≠3) (by decide) (by decide) _ _ rfl (by simp [s,ld,updApp,Prim.apply];omega),
    run_seq,run_rdL (by decide : (1:Fin 42)≠39) (D+1) [5,6,7] [tally rs,packed rs,publicLog rs] [] _ rfl (by decide) (by decide)
      (by simp;omega) (by simp [s,ld,updApp,Prim.apply,state]) (by rfl),
    run_seq,run_frmL_full 8 D [2,7] _ (by decide) (by decide) (by simp [s,ld,updApp,Prim.apply,hq,lim.2.2]),
    run_frmL_full 41 (4*D+2) [4,8] _ (by decide) (by decide) (by simp [s,ld,updApp,Prim.apply,clrL,GGM.length_encodeTuple'];omega)]
  simp [s,ld,updApp,Prim.apply,clrL,GaloisRoundPacket.field]
end Foundations.SealedTagFinalRequest
