import Definitions.Def_Foundations_NonceSealTape

namespace Foundations.NonceOpenVerdict
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Turing ElGamalM GGMHM GlueP NonceSealTape

def reject : W := encodeTuple [[],[]]
def emit (N : ℕ) : Prog 42 :=
  putW 4 [true] ⨾ .prim (.eq 1 4 5) ⨾ .prim (.eq 3 4 6) ⨾
    .ifBit 5 (.ifBit 6 (frmL 41 (width N) [4,2]) (putW 41 reject)) (putW 41 reject)
noncomputable def machine (N : ℕ) := parseM [1,2,3] (emit N) (width N) (width N)

theorem shape (N : ℕ) : (emit N).LoopFree ∧ (emit N).CoinFree := by
  refine ⟨⟨loopFree_putW ..,trivial,trivial,⟨lf_frmL ..,loopFree_putW ..⟩,loopFree_putW ..⟩,?_⟩
  simp only [emit,Prog.CoinFree,Prog.coinFreeB,Bool.and_eq_true_iff]
  exact ⟨coinFree_putW ..,trivial,trivial,⟨cf_frmL ..,coinFree_putW ..⟩,coinFree_putW ..⟩

theorem law (N : ℕ) (v m f : W) (hv : v.length ≤ N) (hm : m.length ≤ N) (hf : f.length ≤ N) :
    (machine N).run (encodeTuple [v,m,f]) =
      PMF.pure (if v = [true] ∧ f = [true] then encodeTuple [[true],m] else reject) := by
  rw [machine,run_parseM _ (by unfold Reserved; decide) _ (shape ..).1 (shape ..).2 _ _ _ rfl
    (by intro z hz; simp at hz; rcases hz with rfl|rfl|rfl <;> simp [width] <;> omega)
    (by simp [GGM.length_encodeTuple',width]; omega)]
  congr 1
  simp only [emit,run_seq,run_putW,run_prim,run_ifBit]
  by_cases h : v = [true] <;> by_cases g : f = [true] <;>
    simp [ld,updApp,Prim.apply,Function.update_apply,h,g,run_putW]
  rw [run_frmL_full 41 (width N) [4,2] _ (by decide) (by decide) (by
    intro i hi; simp at hi; rcases hi with rfl|rfl <;> simp [width] <;> omega)]
  simp [clrL]

theorem cost (N : ℕ) : (machine N).cost ≤ glueBudget N := by
  apply (cost_parseM_le _ (shape N).1 _ _).trans
  apply Nat.mul_le_mul_left; apply Nat.pow_le_pow_left
  simp [emit,pcount,pcount_putW,pcount_frmL,reject,GGM.length_encodeTuple',width]; omega

end Foundations.NonceOpenVerdict
