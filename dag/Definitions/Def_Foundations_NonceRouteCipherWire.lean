import Definitions.Def_Foundations_NonceSealTape

namespace Foundations.NonceRouteCipherWire
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Turing ElGamalM GGMHM GlueP NonceSealTape
abbrev W := List Bool
def prepareEnc (N : ℕ) (ep : W) (ke : W) : Prog 42 :=
  .prim (.copy 7 3) ⨾ putW 9 ep ⨾ .prim (.copy 10 9) ⨾ putW 9 ke ⨾ frmL 8 (width N) [10,9,1,7] ⨾ frmL 41 (width N) [8,2,3,4]
theorem prepareEnc_lf (N : ℕ) (ep : W) (ke : W) : (prepareEnc N ep ke).LoopFree := ⟨trivial,loopFree_putW ..,trivial,loopFree_putW ..,lf_frmL ..,lf_frmL ..⟩
theorem prepareEnc_cf (N : ℕ) (ep : W) (ke : W) : (prepareEnc N ep ke).CoinFree :=
  Bool.and_eq_true_iff.mpr ⟨rfl,Bool.and_eq_true_iff.mpr ⟨coinFree_putW ..,Bool.and_eq_true_iff.mpr ⟨rfl,Bool.and_eq_true_iff.mpr ⟨coinFree_putW ..,Bool.and_eq_true_iff.mpr ⟨cf_frmL ..,cf_frmL ..⟩⟩⟩⟩⟩
noncomputable def prepareEncM (N : ℕ) (ep : W) (ke : W) := parseM [1,2,3,4] (prepareEnc N ep ke) (width N) (width N)
theorem prepareEnc_law (N : ℕ) (ep : W) (ke : W) (m d iv st : W)  (hm : m.length ≤ N) (hd : d.length ≤ N) (hiv : iv.length ≤ N) (hst : st.length ≤ N) (hep : ep.length ≤ N) (hke : ke.length ≤ N) :
    (prepareEncM N ep ke).run (encodeTuple [m,d,iv,st]) = PMF.pure (encodeTuple [encodeTuple [ep,ke,m,iv],d,iv,st]) := by
  rw [prepareEncM,run_parseM _ (by unfold Reserved; decide) _ (prepareEnc_lf ..) (prepareEnc_cf ..) _ _ _ rfl
    (by intro z hz; simp at hz; rcases hz with rfl|rfl|rfl|rfl <;> simp [width] <;> omega)
    (by simp [GGM.length_encodeTuple',width]; omega)]
  congr 1
  change run (prepareEnc N ep ke) _ 41 = _
  simp only [prepareEnc,run_seq]
  rw [run_prim]
  rw [run_putW]
  rw [run_prim]
  rw [run_putW]
  rw [run_frmL_full 8 (width N) [10,9,1,7] _ (by decide) (by decide) (by
    intro i hi; simp at hi; rcases hi with rfl|rfl|rfl|rfl <;>
      simp [ld,updApp,clrL,Prim.apply,Function.update_apply,GGM.length_encodeTuple',width] <;> omega)]
  rw [run_frmL_full 41 (width N) [8,2,3,4] _ (by decide) (by decide) (by
    intro i hi; simp at hi; rcases hi with rfl|rfl|rfl|rfl <;>
      simp [ld,updApp,clrL,Prim.apply,Function.update_apply,GGM.length_encodeTuple',width] <;> omega)]
  simp [updApp,ld,clrL,Prim.apply,Function.update_apply]
theorem prepareEnc_cost (N : ℕ) (ep : W) (ke : W) (hep : ep.length ≤ N) (hke : ke.length ≤ N) : (prepareEncM N ep ke).cost ≤ glueBudget N := by
  apply (cost_parseM_le [1,2,3,4] (prepareEnc_lf ..) _ _).trans
  apply Nat.mul_le_mul_left; apply Nat.pow_le_pow_left
  simp [prepareEnc,pcount,pcount_mvL,pcount_putW,pcount_frmL,width]; omega

def requestTag (N : ℕ) : Prog 42 :=
  .prim (.copy 7 1) ⨾ frmL 8 (width N) [7,2] ⨾ frmL 11 (width N) [8,3] ⨾ putW 9 [true] ⨾ frmL 10 (width N) [9,1,4] ⨾ frmL 41 (width N) [11,10]
theorem requestTag_lf (N : ℕ) : (requestTag N).LoopFree := ⟨trivial,lf_frmL ..,lf_frmL ..,loopFree_putW ..,lf_frmL ..,lf_frmL ..⟩
theorem requestTag_cf (N : ℕ) : (requestTag N).CoinFree :=
  Bool.and_eq_true_iff.mpr ⟨rfl,Bool.and_eq_true_iff.mpr ⟨cf_frmL ..,Bool.and_eq_true_iff.mpr ⟨cf_frmL ..,Bool.and_eq_true_iff.mpr ⟨coinFree_putW ..,Bool.and_eq_true_iff.mpr ⟨cf_frmL ..,cf_frmL ..⟩⟩⟩⟩⟩
noncomputable def requestTagM (N : ℕ) := parseM [1,2,3,4] (requestTag N) (width N) (width N)
theorem requestTag_law (N : ℕ) (c d iv st : W)  (hc : c.length ≤ N) (hd : d.length ≤ N) (hiv : iv.length ≤ N) (hst : st.length ≤ N) :
    (requestTagM N).run (encodeTuple [c,d,iv,st]) = PMF.pure (encodeTuple [encodeTuple [encodeTuple [c,d],iv],encodeTuple [[true],c,st]]) := by
  rw [requestTagM,run_parseM _ (by unfold Reserved; decide) _ (requestTag_lf ..) (requestTag_cf ..) _ _ _ rfl
    (by intro z hz; simp at hz; rcases hz with rfl|rfl|rfl|rfl <;> simp [width] <;> omega)
    (by simp [GGM.length_encodeTuple',width]; omega)]
  congr 1
  change run (requestTag N) _ 41 = _
  simp only [requestTag,run_seq]
  rw [run_prim]
  rw [run_frmL_full 8 (width N) [7,2] _ (by decide) (by decide) (by
    intro i hi; simp at hi; rcases hi with rfl|rfl <;>
      simp [ld,updApp,clrL,Prim.apply,Function.update_apply,GGM.length_encodeTuple',width] <;> omega)]
  rw [run_frmL_full 11 (width N) [8,3] _ (by decide) (by decide) (by
    intro i hi; simp at hi; rcases hi with rfl|rfl <;>
      simp [ld,updApp,clrL,Prim.apply,Function.update_apply,GGM.length_encodeTuple',width] <;> omega)]
  rw [run_putW]
  rw [run_frmL_full 10 (width N) [9,1,4] _ (by decide) (by decide) (by
    intro i hi; simp at hi; rcases hi with rfl|rfl|rfl <;>
      simp [ld,updApp,clrL,Prim.apply,Function.update_apply,GGM.length_encodeTuple',width] <;> omega)]
  rw [run_frmL_full 41 (width N) [11,10] _ (by decide) (by decide) (by
    intro i hi; simp at hi; rcases hi with rfl|rfl <;>
      simp [ld,updApp,clrL,Prim.apply,Function.update_apply,GGM.length_encodeTuple',width] <;> omega)]
  simp [updApp,ld,clrL,Prim.apply,Function.update_apply]
theorem requestTag_cost (N : ℕ)  : (requestTagM N).cost ≤ glueBudget N := by
  apply (cost_parseM_le [1,2,3,4] (requestTag_lf ..) _ _).trans
  apply Nat.mul_le_mul_left; apply Nat.pow_le_pow_left
  simp [requestTag,pcount,pcount_mvL,pcount_putW,pcount_frmL,width]; omega

end Foundations.NonceRouteCipherWire
