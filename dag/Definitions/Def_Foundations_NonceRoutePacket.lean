import Definitions.Def_Foundations_NonceSealTape

namespace Foundations.NonceRoutePacket
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Turing ElGamalM GGMHM GlueP NonceSealTape
abbrev W := List Bool
def prepareSign (N : ℕ) (mp : W) (km : W) : Prog 42 :=
  .prim (.copy 7 1) ⨾ frmL 8 (width N) [7,3] ⨾ putW 9 km ⨾ .prim (.copy 12 9) ⨾ putW 9 mp ⨾ frmL 10 (width N) [9,12,8,4] ⨾ frmL 41 (width N) [10,2,1,5]
theorem prepareSign_lf (N : ℕ) (mp : W) (km : W) : (prepareSign N mp km).LoopFree := ⟨trivial,lf_frmL ..,loopFree_putW ..,trivial,loopFree_putW ..,lf_frmL ..,lf_frmL ..⟩
theorem prepareSign_cf (N : ℕ) (mp : W) (km : W) : (prepareSign N mp km).CoinFree :=
  Bool.and_eq_true_iff.mpr ⟨rfl,Bool.and_eq_true_iff.mpr ⟨cf_frmL ..,Bool.and_eq_true_iff.mpr ⟨coinFree_putW ..,Bool.and_eq_true_iff.mpr ⟨rfl,Bool.and_eq_true_iff.mpr ⟨coinFree_putW ..,Bool.and_eq_true_iff.mpr ⟨cf_frmL ..,cf_frmL ..⟩⟩⟩⟩⟩⟩
noncomputable def prepareSignM (N : ℕ) (mp : W) (km : W) := parseM [1,2,3,4,5] (prepareSign N mp km) (width N) (width N)
theorem prepareSign_law (N : ℕ) (mp : W) (km : W) (c flag d iv st : W)  (hc : c.length ≤ N) (hflag : flag.length ≤ N) (hd : d.length ≤ N) (hiv : iv.length ≤ N) (hst : st.length ≤ N) (hmp : mp.length ≤ N) (hkm : km.length ≤ N) :
    (prepareSignM N mp km).run (encodeTuple [c,flag,d,iv,st]) = PMF.pure (encodeTuple [encodeTuple [mp,km,encodeTuple [c,d],iv],flag,c,st]) := by
  rw [prepareSignM,run_parseM _ (by unfold Reserved; decide) _ (prepareSign_lf ..) (prepareSign_cf ..) _ _ _ rfl
    (by intro z hz; simp at hz; rcases hz with rfl|rfl|rfl|rfl|rfl <;> simp [width] <;> omega)
    (by simp [GGM.length_encodeTuple',width]; omega)]
  congr 1
  change run (prepareSign N mp km) _ 41 = _
  simp only [prepareSign,run_seq]
  rw [run_prim]
  rw [run_frmL_full 8 (width N) [7,3] _ (by decide) (by decide) (by
    intro i hi; simp at hi; rcases hi with rfl|rfl <;>
      simp [ld,updApp,clrL,Prim.apply,Function.update_apply,GGM.length_encodeTuple',width] <;> omega)]
  rw [run_putW]
  rw [run_prim]
  rw [run_putW]
  rw [run_frmL_full 10 (width N) [9,12,8,4] _ (by decide) (by decide) (by
    intro i hi; simp at hi; rcases hi with rfl|rfl|rfl|rfl <;>
      simp [ld,updApp,clrL,Prim.apply,Function.update_apply,GGM.length_encodeTuple',width] <;> omega)]
  rw [run_frmL_full 41 (width N) [10,2,1,5] _ (by decide) (by decide) (by
    intro i hi; simp at hi; rcases hi with rfl|rfl|rfl|rfl <;>
      simp [ld,updApp,clrL,Prim.apply,Function.update_apply,GGM.length_encodeTuple',width] <;> omega)]
  simp [updApp,ld,clrL,Prim.apply,Function.update_apply]
theorem prepareSign_cost (N : ℕ) (mp : W) (km : W) (hmp : mp.length ≤ N) (hkm : km.length ≤ N) : (prepareSignM N mp km).cost ≤ glueBudget N := by
  apply (cost_parseM_le [1,2,3,4,5] (prepareSign_lf ..) _ _).trans
  apply Nat.mul_le_mul_left; apply Nat.pow_le_pow_left
  simp [prepareSign,pcount,pcount_mvL,pcount_putW,pcount_frmL,width]; omega

def duplicate (N : ℕ) : Prog 42 :=
  .prim (.copy 3 1) ⨾ .prim (.copy 4 2) ⨾ frmL 5 (width N) [3,4] ⨾ frmL 41 (width N) [5,1,2]
theorem duplicate_lf (N : ℕ) : (duplicate N).LoopFree := ⟨trivial,trivial,lf_frmL ..,lf_frmL ..⟩
theorem duplicate_cf (N : ℕ) : (duplicate N).CoinFree :=
  Bool.and_eq_true_iff.mpr ⟨rfl,Bool.and_eq_true_iff.mpr ⟨rfl,Bool.and_eq_true_iff.mpr ⟨cf_frmL ..,cf_frmL ..⟩⟩⟩
noncomputable def duplicateM (N : ℕ) := parseM [1,2] (duplicate N) (width N) (width N)
theorem duplicate_law (N : ℕ) (st q : W)  (hst : st.length ≤ N) (hq : q.length ≤ N) :
    (duplicateM N).run (encodeTuple [st,q]) = PMF.pure (encodeTuple [encodeTuple [st,q],st,q]) := by
  rw [duplicateM,run_parseM _ (by unfold Reserved; decide) _ (duplicate_lf ..) (duplicate_cf ..) _ _ _ rfl
    (by intro z hz; simp at hz; rcases hz with rfl|rfl <;> simp [width] <;> omega)
    (by simp [GGM.length_encodeTuple',width]; omega)]
  congr 1
  change run (duplicate N) _ 41 = _
  simp only [duplicate,run_seq]
  rw [run_prim]
  rw [run_prim]
  rw [run_frmL_full 5 (width N) [3,4] _ (by decide) (by decide) (by
    intro i hi; simp at hi; rcases hi with rfl|rfl <;>
      simp [ld,updApp,clrL,Prim.apply,Function.update_apply,GGM.length_encodeTuple',width] <;> omega)]
  rw [run_frmL_full 41 (width N) [5,1,2] _ (by decide) (by decide) (by
    intro i hi; simp at hi; rcases hi with rfl|rfl|rfl <;>
      simp [ld,updApp,clrL,Prim.apply,Function.update_apply,GGM.length_encodeTuple',width] <;> omega)]
  simp [updApp,ld,clrL,Prim.apply,Function.update_apply]
theorem duplicate_cost (N : ℕ)  : (duplicateM N).cost ≤ glueBudget N := by
  apply (cost_parseM_le [1,2] (duplicate_lf ..) _ _).trans
  apply Nat.mul_le_mul_left; apply Nat.pow_le_pow_left
  simp [duplicate,pcount,pcount_mvL,pcount_putW,pcount_frmL,width]; omega

end Foundations.NonceRoutePacket
