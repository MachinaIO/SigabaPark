import Definitions.Def_Foundations_NonceRouteIntegrityWire
import Definitions.Def_Foundations_NonceRouteCipher

namespace Foundations.NonceRouteSelect
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Turing ElGamalM GGMHM GlueP NonceSealTape

def emit (N : ℕ) : Prog 42 :=
  .ifBit 2 (.prim (.copy 41 1)) (frmL 6 (width N) [4,5,3] ⨾ frmL 41 (width N) [7,6])
noncomputable def machine (N : ℕ) := parseM [1,2,3] (emit N) (width N) (width N)

theorem shape (N : ℕ) : (emit N).LoopFree ∧ (emit N).CoinFree :=
  ⟨⟨trivial,lf_frmL ..,lf_frmL ..⟩,Bool.and_eq_true_iff.mpr ⟨rfl,Bool.and_eq_true_iff.mpr ⟨cf_frmL ..,cf_frmL ..⟩⟩⟩

theorem law (N : ℕ) (packed flag st : W) (hp : packed.length ≤ N) (hf : flag.length ≤ N) (hs : st.length ≤ N) :
    (machine N).run (encodeTuple [packed,flag,st]) =
      PMF.pure (if hd flag then packed else encodeTuple [[],encodeTuple [[],[],st]]) := by
  rw [machine,run_parseM _ (by unfold Reserved; decide) _ (shape ..).1 (shape ..).2 _ _ _ rfl
    (by intro z hz; simp at hz; rcases hz with rfl|rfl|rfl <;> simp [width] <;> omega)
    (by simp [GGM.length_encodeTuple',width]; omega)]
  congr 1
  cases b : hd flag <;> simp [emit,run_ifBit,ld,updApp,b,run_prim,Prim.apply,Function.update_apply,run_seq]
  rw [run_frmL_full 6 (width N) [4,5,3] _ (by decide) (by decide) (by
    intro i hi; simp at hi; rcases hi with rfl|rfl|rfl <;> simp [width] <;> omega)]
  rw [run_frmL_full 41 (width N) [7,6] _ (by decide) (by decide) (by
    intro i hi; simp at hi; rcases hi with rfl|rfl <;> simp [clrL,GGM.length_encodeTuple',width] <;> omega)]
  simp [clrL]

theorem cost (N : ℕ) : (machine N).cost ≤ glueBudget N := by
  apply (cost_parseM_le _ (shape N).1 _ _).trans
  apply Nat.mul_le_mul_left; apply Nat.pow_le_pow_left
  simp [emit,pcount,pcount_frmL,width]; omega

end Foundations.NonceRouteSelect
