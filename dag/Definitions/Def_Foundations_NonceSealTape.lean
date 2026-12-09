import Definitions.Def_Foundations_AssociatedEtMPrivacy
import Definitions.Def_Foundations_Impl_GenericThresholdDec_Wires

/-! Frame the two calls of nonce-based encrypt-then-MAC, retaining the nonce
and the associated data across the cipher call and the ciphertext across the MAC call. -/
namespace Foundations.NonceSealTape
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Turing ElGamalM GGMHM GlueP
abbrev W := List Bool
def width (N : ℕ) := 64*(N+1)
def glueBudget (N : ℕ) := GGMHM.KM*(256*(width N+1))^2

def first (N : ℕ) (e : ℕ) (ep : W) : Prog 42 :=
  mvL 8 2 e ⨾ putW 9 ep ⨾ .prim (.copy 7 5) ⨾ frmL 10 (width N) [9,8,3,7] ⨾ frmL 41 (width N) [10,2,4,5]
theorem first_lf (N : ℕ) (e : ℕ) (ep : W) : (first N e ep).LoopFree := ⟨lf_mvL ..,loopFree_putW ..,trivial,lf_frmL ..,lf_frmL ..⟩
theorem first_cf (N : ℕ) (e : ℕ) (ep : W) : (first N e ep).CoinFree :=
  Bool.and_eq_true_iff.mpr ⟨cf_mvL ..,Bool.and_eq_true_iff.mpr ⟨coinFree_putW ..,Bool.and_eq_true_iff.mpr ⟨rfl,Bool.and_eq_true_iff.mpr ⟨cf_frmL ..,cf_frmL ..⟩⟩⟩⟩
noncomputable def firstM (N : ℕ) (e : ℕ) (ep : W) := parseM [1,2,3,4,5] (first N e ep) (width N) (width N)
theorem first_law (N : ℕ) (e : ℕ) (ep : W) (ap ke km m d iv : W) (he : ke.length=e) (hap : ap.length ≤ N) (hke : ke.length ≤ N) (hkm : km.length ≤ N) (hm : m.length ≤ N) (hd : d.length ≤ N) (hiv : iv.length ≤ N) (hep : ep.length ≤ N) :
    (firstM N e ep).run (encodeTuple [ap,ke++km,m,d,iv]) = PMF.pure (encodeTuple [encodeTuple [ep,ke,m,iv],km,d,iv]) := by
  rw [firstM,run_parseM _ (by unfold Reserved; decide) _ (first_lf ..) (first_cf ..) _ _ _ rfl
    (by intro z hz; simp at hz; rcases hz with rfl|rfl|rfl|rfl|rfl <;> simp [width] <;> omega)
    (by simp [GGM.length_encodeTuple',width]; omega)]
  congr 1
  change run (first N e ep) _ 41 = _
  simp only [first,run_seq]
  rw [run_mvL (by decide)]
  rw [run_putW]
  rw [run_prim]
  rw [run_frmL_full 10 (width N) [9,8,3,7] _ (by decide) (by decide) (by
    intro i hi; simp at hi; rcases hi with rfl|rfl|rfl|rfl <;>
      simp [ld,updApp,clrL,Prim.apply,Function.update_apply,GGM.length_encodeTuple',width,List.take_left' he,List.drop_left' he] <;> omega)]
  rw [run_frmL_full 41 (width N) [10,2,4,5] _ (by decide) (by decide) (by
    intro i hi; simp at hi; rcases hi with rfl|rfl|rfl|rfl <;>
      simp [ld,updApp,clrL,Prim.apply,Function.update_apply,GGM.length_encodeTuple',width,List.take_left' he,List.drop_left' he] <;> omega)]
  simp [updApp,ld,clrL,Prim.apply,Function.update_apply,List.take_left' he,List.drop_left' he]
theorem first_cost (N : ℕ) (e : ℕ) (ep : W) (hep : ep.length ≤ N) (he : e ≤ N) : (firstM N e ep).cost ≤ glueBudget N := by
  apply (cost_parseM_le [1,2,3,4,5] (first_lf ..) _ _).trans
  apply Nat.mul_le_mul_left; apply Nat.pow_le_pow_left
  simp [first,pcount,pcount_mvL,pcount_putW,pcount_frmL,width]; omega

def second (N : ℕ) (mp : W) : Prog 42 :=
  .prim (.copy 7 1) ⨾ frmL 8 (width N) [7,3] ⨾ putW 9 mp ⨾ frmL 10 (width N) [9,2,8,4] ⨾ frmL 41 (width N) [10,1]
theorem second_lf (N : ℕ) (mp : W) : (second N mp).LoopFree := ⟨trivial,lf_frmL ..,loopFree_putW ..,lf_frmL ..,lf_frmL ..⟩
theorem second_cf (N : ℕ) (mp : W) : (second N mp).CoinFree :=
  Bool.and_eq_true_iff.mpr ⟨rfl,Bool.and_eq_true_iff.mpr ⟨cf_frmL ..,Bool.and_eq_true_iff.mpr ⟨coinFree_putW ..,Bool.and_eq_true_iff.mpr ⟨cf_frmL ..,cf_frmL ..⟩⟩⟩⟩
noncomputable def secondM (N : ℕ) (mp : W) := parseM [1,2,3,4] (second N mp) (width N) (width N)
theorem second_law (N : ℕ) (mp : W) (c km d iv : W)  (hc : c.length ≤ N) (hkm : km.length ≤ N) (hd : d.length ≤ N) (hiv : iv.length ≤ N) (hmp : mp.length ≤ N) :
    (secondM N mp).run (encodeTuple [c,km,d,iv]) = PMF.pure (encodeTuple [encodeTuple [mp,km,encodeTuple [c,d],iv],c]) := by
  rw [secondM,run_parseM _ (by unfold Reserved; decide) _ (second_lf ..) (second_cf ..) _ _ _ rfl
    (by intro z hz; simp at hz; rcases hz with rfl|rfl|rfl|rfl <;> simp [width] <;> omega)
    (by simp [GGM.length_encodeTuple',width]; omega)]
  congr 1
  change run (second N mp) _ 41 = _
  simp only [second,run_seq]
  rw [run_prim]
  rw [run_frmL_full 8 (width N) [7,3] _ (by decide) (by decide) (by
    intro i hi; simp at hi; rcases hi with rfl|rfl <;>
      simp [ld,updApp,clrL,Prim.apply,Function.update_apply,GGM.length_encodeTuple',width] <;> omega)]
  rw [run_putW]
  rw [run_frmL_full 10 (width N) [9,2,8,4] _ (by decide) (by decide) (by
    intro i hi; simp at hi; rcases hi with rfl|rfl|rfl|rfl <;>
      simp [ld,updApp,clrL,Prim.apply,Function.update_apply,GGM.length_encodeTuple',width] <;> omega)]
  rw [run_frmL_full 41 (width N) [10,1] _ (by decide) (by decide) (by
    intro i hi; simp at hi; rcases hi with rfl|rfl <;>
      simp [ld,updApp,clrL,Prim.apply,Function.update_apply,GGM.length_encodeTuple',width] <;> omega)]
  simp [updApp,ld,clrL,Prim.apply,Function.update_apply]
theorem second_cost (N : ℕ) (mp : W) (hmp : mp.length ≤ N) : (secondM N mp).cost ≤ glueBudget N := by
  apply (cost_parseM_le [1,2,3,4] (second_lf ..) _ _).trans
  apply Nat.mul_le_mul_left; apply Nat.pow_le_pow_left
  simp [second,pcount,pcount_mvL,pcount_putW,pcount_frmL,width]; omega

def last (N : ℕ) : Prog 42 :=
  frmL 3 (width N) [2,1] ⨾ frmL 41 (width N) [3]
theorem last_lf (N : ℕ) : (last N).LoopFree := ⟨lf_frmL ..,lf_frmL ..⟩
theorem last_cf (N : ℕ) : (last N).CoinFree :=
  Bool.and_eq_true_iff.mpr ⟨cf_frmL ..,cf_frmL ..⟩
noncomputable def lastM (N : ℕ) := parseM [1,2] (last N) (width N) (width N)
theorem last_law (N : ℕ) (t c : W)  (ht : t.length ≤ N) (hc : c.length ≤ N) :
    (lastM N).run (encodeTuple [t,c]) = PMF.pure (encodeTuple [encodeTuple [c,t]]) := by
  rw [lastM,run_parseM _ (by unfold Reserved; decide) _ (last_lf ..) (last_cf ..) _ _ _ rfl
    (by intro z hz; simp at hz; rcases hz with rfl|rfl <;> simp [width] <;> omega)
    (by simp [GGM.length_encodeTuple',width]; omega)]
  congr 1
  change run (last N) _ 41 = _
  simp only [last,run_seq]
  rw [run_frmL_full 3 (width N) [2,1] _ (by decide) (by decide) (by
    intro i hi; simp at hi; rcases hi with rfl|rfl <;>
      simp [ld,updApp,clrL,Prim.apply,Function.update_apply,GGM.length_encodeTuple',width] <;> omega)]
  rw [run_frmL_full 41 (width N) [3] _ (by decide) (by decide) (by
    intro i hi; simp at hi; rcases hi with rfl <;>
      simp [ld,updApp,clrL,Prim.apply,Function.update_apply,GGM.length_encodeTuple',width] <;> omega)]
  simp [updApp,ld,clrL,Prim.apply,Function.update_apply]
theorem last_cost (N : ℕ)  : (lastM N).cost ≤ glueBudget N := by
  apply (cost_parseM_le [1,2] (last_lf ..) _ _).trans
  apply Nat.mul_le_mul_left; apply Nat.pow_le_pow_left
  simp [last,pcount,pcount_mvL,pcount_putW,pcount_frmL,width]; omega

end Foundations.NonceSealTape
