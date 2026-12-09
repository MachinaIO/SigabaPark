import Definitions.Def_Foundations_NonceSealTape

namespace Foundations.MultiKeyReplyFormat
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Turing ElGamalM GGMHM GlueP NonceSealTape

def saveP (N : ℕ) : Prog 42 := frmL 6 (width N) [2,3,4] ⨾ frmL 41 (width N) [1,6]
theorem saveLF (N : ℕ) : (saveP N).LoopFree := ⟨lf_frmL ..,lf_frmL ..⟩
theorem saveCF (N : ℕ) : (saveP N).CoinFree := Bool.and_eq_true_iff.mpr ⟨cf_frmL ..,cf_frmL ..⟩
noncomputable def saveM (N : ℕ) := parseM [1,2,3,4] (saveP N) (width N) (width N)
theorem save_law (N : ℕ) (a b c d : W) (ha : a.length≤N) (hb : b.length≤N) (hc : c.length≤N) (hd : d.length≤N) :
    (saveM N).run (encodeTuple [a,b,c,d])=PMF.pure (encodeTuple [a,encodeTuple [b,c,d]]) := by
  rw [saveM,run_parseM _ (by unfold Reserved;decide) _ (saveLF _) (saveCF _) _ _ _ rfl
    (by intro z hz;simp at hz;rcases hz with rfl|rfl|rfl|rfl <;> simp [width] <;> omega)
    (by simp [GGM.length_encodeTuple',width];omega)]
  congr 1
  change run (saveP N) _ 41 = _
  simp only [saveP,run_seq]
  rw [run_frmL_full 6 (width N) [2,3,4] _ (by decide) (by decide) (by
    intro i hi;simp at hi;rcases hi with rfl|rfl|rfl <;>
      simp [ld,updApp,clrL,Function.update_apply,GGM.length_encodeTuple',width] <;> omega)]
  rw [run_frmL_full 41 (width N) [1,6] _ (by decide) (by decide) (by
    intro i hi;simp at hi;rcases hi with rfl|rfl <;>
      simp [ld,updApp,clrL,Function.update_apply,GGM.length_encodeTuple',width] <;> omega)]
  simp [ld,updApp,clrL,Function.update_apply]

theorem save_cost (N : ℕ) : (saveM N).cost ≤ glueBudget N := by
  apply (cost_parseM_le [1,2,3,4] (saveLF _) _ _).trans
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left
  simp [saveP,pcount,pcount_frmL,width];omega

def rotateP (N : ℕ) : Prog 42 := frmL 41 (width N) [2,3,1,4]
theorem rotateLF (N : ℕ) : (rotateP N).LoopFree := lf_frmL ..
theorem rotateCF (N : ℕ) : (rotateP N).CoinFree := cf_frmL ..
noncomputable def rotateM (N : ℕ) := parseM [1,2,3,4] (rotateP N) (width N) (width N)
theorem rotate_law (N : ℕ) (a b c d : W) (ha : a.length≤N) (hb : b.length≤N) (hc : c.length≤N) (hd : d.length≤N) :
    (rotateM N).run (encodeTuple [a,b,c,d])=PMF.pure (encodeTuple [b,c,a,d]) := by
  rw [rotateM,run_parseM _ (by unfold Reserved;decide) _ (rotateLF _) (rotateCF _) _ _ _ rfl
    (by intro z hz;simp at hz;rcases hz with rfl|rfl|rfl|rfl <;> simp [width] <;> omega)
    (by simp [GGM.length_encodeTuple',width];omega)]
  congr 1
  change run (rotateP N) _ 41 = _
  simp only [rotateP,run_seq]
  rw [run_frmL_full _ _ _ _ (by decide) (by decide) (by
    intro i hi;simp at hi;rcases hi with rfl|rfl|rfl|rfl <;>
      simp [ld,updApp,clrL,Function.update_apply,GGM.length_encodeTuple',width] <;> omega)]
  simp [ld,updApp,clrL,Function.update_apply]

theorem rotate_cost (N : ℕ) : (rotateM N).cost ≤ glueBudget N := by
  apply (cost_parseM_le [1,2,3,4] (rotateLF _) _ _).trans
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left
  simp [rotateP,pcount,pcount_frmL,width];omega

def swapP (N : ℕ) : Prog 42 := frmL 41 (width N) [2,1,3,4]
theorem swapLF (N : ℕ) : (swapP N).LoopFree := lf_frmL ..
theorem swapCF (N : ℕ) : (swapP N).CoinFree := cf_frmL ..
noncomputable def swapM (N : ℕ) := parseM [1,2,3,4] (swapP N) (width N) (width N)
theorem swap_law (N : ℕ) (a b c d : W) (ha : a.length≤N) (hb : b.length≤N) (hc : c.length≤N) (hd : d.length≤N) :
    (swapM N).run (encodeTuple [a,b,c,d])=PMF.pure (encodeTuple [b,a,c,d]) := by
  rw [swapM,run_parseM _ (by unfold Reserved;decide) _ (swapLF _) (swapCF _) _ _ _ rfl
    (by intro z hz;simp at hz;rcases hz with rfl|rfl|rfl|rfl <;> simp [width] <;> omega)
    (by simp [GGM.length_encodeTuple',width];omega)]
  congr 1
  change run (swapP N) _ 41 = _
  simp only [swapP,run_seq]
  rw [run_frmL_full _ _ _ _ (by decide) (by decide) (by
    intro i hi;simp at hi;rcases hi with rfl|rfl|rfl|rfl <;>
      simp [ld,updApp,clrL,Function.update_apply,GGM.length_encodeTuple',width] <;> omega)]
  simp [ld,updApp,clrL,Function.update_apply]

theorem swap_cost (N : ℕ) : (swapM N).cost ≤ glueBudget N := by
  apply (cost_parseM_le [1,2,3,4] (swapLF _) _ _).trans
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left
  simp [swapP,pcount,pcount_frmL,width];omega


def first (x y z : W) : W := if x=[] then (if y=[] then z else y) else x

def finishP (N : ℕ) : Prog 42 :=
  .ifBlank 1 (.ifBlank 2 (.prim (.copy 6 3)) (.prim (.copy 6 2))) (.prim (.copy 6 1)) ⨾
    frmL 41 (width N) [6,4]
theorem finishLF (N : ℕ) : (finishP N).LoopFree := ⟨⟨⟨trivial,trivial⟩,trivial⟩,lf_frmL ..⟩
theorem finishCF (N : ℕ) : (finishP N).CoinFree :=
  Bool.and_eq_true_iff.mpr ⟨rfl,cf_frmL ..⟩
noncomputable def finishM (N : ℕ) := parseM [1,2,3,4] (finishP N) (width N) (width N)
theorem finish_law (N : ℕ) (a b c d : W) (ha : a.length≤N) (hb : b.length≤N) (hc : c.length≤N) (hd : d.length≤N) :
    (finishM N).run (encodeTuple [a,b,c,d])=PMF.pure (encodeTuple [first a b c,d]) := by
  rw [finishM,run_parseM _ (by unfold Reserved;decide) _ (finishLF _) (finishCF _) _ _ _ rfl
    (by intro z hz;simp at hz;rcases hz with rfl|rfl|rfl|rfl <;> simp [width] <;> omega)
    (by simp [GGM.length_encodeTuple',width];omega)]
  congr 1
  change run (finishP N) _ 41 = _
  by_cases hx : a=[] <;> by_cases hy : b=[]
  all_goals
    simp only [first,finishP,run_seq,run_ifBlank,ld,updApp,Function.update_apply,List.nil_append,hx,hy,
      if_pos,if_neg,ite_true,ite_false,run_prim,Prim.apply]
    rw [run_frmL_full _ _ _ _ (by decide) (by decide) (by
      intro i hi;simp at hi;rcases hi with rfl|rfl <;> simp [hx,hy,Function.update_apply,width] <;> omega)]
    simp [hx,hy,Function.update_apply,clrL]

theorem finish_cost (N : ℕ) : (finishM N).cost ≤ glueBudget N := by
  apply (cost_parseM_le [1,2,3,4] (finishLF _) _ _).trans
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left
  simp [finishP,pcount,pcount_frmL,width];omega

end Foundations.MultiKeyReplyFormat
