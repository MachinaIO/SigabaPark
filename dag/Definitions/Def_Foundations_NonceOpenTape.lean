import Definitions.Def_Foundations_NonceSealEncrypt

namespace Foundations.NonceOpenTape
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Turing ElGamalM GGMHM GlueP NonceSealTape
def prepare (N : ℕ) (e : ℕ) (ep : W) (mp : W) : Prog 42 :=
  mvL 8 2 e ⨾ .prim (.copy 12 3) ⨾ .prim (.copy 13 6) ⨾ putW 9 ep ⨾ frmL 10 (width N) [9,8,3,6] ⨾ putW 9 mp ⨾ frmL 14 (width N) [12,5] ⨾ frmL 15 (width N) [9,2,14,4,13] ⨾ frmL 41 (width N) [10,15,11]
theorem prepare_lf (N : ℕ) (e : ℕ) (ep : W) (mp : W) : (prepare N e ep mp).LoopFree := ⟨lf_mvL ..,trivial,trivial,loopFree_putW ..,lf_frmL ..,loopFree_putW ..,lf_frmL ..,lf_frmL ..,lf_frmL ..⟩
theorem prepare_cf (N : ℕ) (e : ℕ) (ep : W) (mp : W) : (prepare N e ep mp).CoinFree :=
  Bool.and_eq_true_iff.mpr ⟨cf_mvL ..,Bool.and_eq_true_iff.mpr ⟨rfl,Bool.and_eq_true_iff.mpr ⟨rfl,Bool.and_eq_true_iff.mpr ⟨coinFree_putW ..,Bool.and_eq_true_iff.mpr ⟨cf_frmL ..,Bool.and_eq_true_iff.mpr ⟨coinFree_putW ..,Bool.and_eq_true_iff.mpr ⟨cf_frmL ..,Bool.and_eq_true_iff.mpr ⟨cf_frmL ..,cf_frmL ..⟩⟩⟩⟩⟩⟩⟩⟩
noncomputable def prepareM (N : ℕ) (e : ℕ) (ep : W) (mp : W) := parseM [2,1,3,4,5,6,11] (prepare N e ep mp) (width N) (width N)
theorem prepare_law (N : ℕ) (e : ℕ) (ep : W) (mp : W) (ke km ap c t d iv flag : W) (he : ke.length=e) (hke : ke.length ≤ N) (hkm : km.length ≤ N) (hap : ap.length ≤ N) (hc : c.length ≤ N) (ht : t.length ≤ N) (hd : d.length ≤ N) (hiv : iv.length ≤ N) (hflag : flag.length ≤ N) (hep : ep.length ≤ N) (hmp : mp.length ≤ N) :
    (prepareM N e ep mp).run (encodeTuple [ke++km,ap,c,t,d,iv,flag]) = PMF.pure (encodeTuple [encodeTuple [ep,ke,c,iv],encodeTuple [mp,km,encodeTuple [c,d],t,iv],flag]) := by
  rw [prepareM,run_parseM _ (by unfold Reserved; decide) _ (prepare_lf ..) (prepare_cf ..) _ _ _ rfl
    (by intro z hz; simp at hz; rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [width] <;> omega)
    (by simp [GGM.length_encodeTuple',width]; omega)]
  congr 1
  change run (prepare N e ep mp) _ 41 = _
  simp only [prepare,run_seq]
  rw [run_mvL (by decide)]
  rw [run_prim]
  rw [run_prim]
  rw [run_putW 9 ep]
  rw [run_frmL_full 10 (width N) [9,8,3,6] _ (by decide) (by decide) (by
    intro i hi; simp at hi; rcases hi with rfl|rfl|rfl|rfl <;>
      simp [ld,updApp,clrL,Prim.apply,Function.update_apply,GGM.length_encodeTuple',width,List.take_left' he,List.drop_left' he] <;> omega)]
  rw [run_putW 9 mp]
  rw [run_frmL_full 14 (width N) [12,5] _ (by decide) (by decide) (by
    intro i hi; simp at hi; rcases hi with rfl|rfl <;>
      simp [ld,updApp,clrL,Prim.apply,Function.update_apply,GGM.length_encodeTuple',width,List.take_left' he,List.drop_left' he] <;> omega)]
  rw [run_frmL_full 15 (width N) [9,2,14,4,13] _ (by decide) (by decide) (by
    intro i hi; simp at hi; rcases hi with rfl|rfl|rfl|rfl|rfl <;>
      simp [ld,updApp,clrL,Prim.apply,Function.update_apply,GGM.length_encodeTuple',width,List.take_left' he,List.drop_left' he] <;> omega)]
  rw [run_frmL_full 41 (width N) [10,15,11] _ (by decide) (by decide) (by
    intro i hi; simp at hi; rcases hi with rfl|rfl|rfl <;>
      simp [ld,updApp,clrL,Prim.apply,Function.update_apply,GGM.length_encodeTuple',width,List.take_left' he,List.drop_left' he] <;> omega)]
  simp [updApp,ld,clrL,Prim.apply,Function.update_apply,List.take_left' he,List.drop_left' he]
theorem prepare_cost (N : ℕ) (e : ℕ) (ep : W) (mp : W) (hep : ep.length ≤ N) (hmp : mp.length ≤ N) (he : e ≤ N) : (prepareM N e ep mp).cost ≤ glueBudget N := by
  apply (cost_parseM_le [2,1,3,4,5,6,11] (prepare_lf ..) _ _).trans
  apply Nat.mul_le_mul_left; apply Nat.pow_le_pow_left
  simp [prepare,pcount,pcount_mvL,pcount_putW,pcount_frmL,width]; omega

def swap (N : ℕ) : Prog 42 :=
  .prim (.copy 4 2) ⨾ frmL 41 (width N) [4,1,3]
theorem swap_lf (N : ℕ) : (swap N).LoopFree := ⟨trivial,lf_frmL ..⟩
theorem swap_cf (N : ℕ) : (swap N).CoinFree :=
  Bool.and_eq_true_iff.mpr ⟨rfl,cf_frmL ..⟩
noncomputable def swapM (N : ℕ) := parseM [1,2,3] (swap N) (width N) (width N)
theorem swap_law (N : ℕ) (m verify flag : W)  (hm : m.length ≤ N) (hverify : verify.length ≤ N) (hflag : flag.length ≤ N) :
    (swapM N).run (encodeTuple [m,verify,flag]) = PMF.pure (encodeTuple [verify,m,flag]) := by
  rw [swapM,run_parseM _ (by unfold Reserved; decide) _ (swap_lf ..) (swap_cf ..) _ _ _ rfl
    (by intro z hz; simp at hz; rcases hz with rfl|rfl|rfl <;> simp [width] <;> omega)
    (by simp [GGM.length_encodeTuple',width]; omega)]
  congr 1
  change run (swap N) _ 41 = _
  simp only [swap,run_seq]
  rw [run_prim]
  rw [run_frmL_full 41 (width N) [4,1,3] _ (by decide) (by decide) (by
    intro i hi; simp at hi; rcases hi with rfl|rfl|rfl <;>
      simp [ld,updApp,clrL,Prim.apply,Function.update_apply,GGM.length_encodeTuple',width] <;> omega)]
  simp [updApp,ld,clrL,Prim.apply,Function.update_apply]
theorem swap_cost (N : ℕ)  : (swapM N).cost ≤ glueBudget N := by
  apply (cost_parseM_le [1,2,3] (swap_lf ..) _ _).trans
  apply Nat.mul_le_mul_left; apply Nat.pow_le_pow_left
  simp [swap,pcount,pcount_mvL,pcount_putW,pcount_frmL,width]; omega

end Foundations.NonceOpenTape
