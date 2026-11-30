import Definitions.Def_Foundations_NonceRoutePacket
import Definitions.Def_Foundations_NonceSealEncrypt

namespace Foundations.NonceRouteReply
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Turing ElGamalM GGMHM GlueP NonceSealTape

def emit (N : ℕ) : Prog 42 :=
  frmL 6 (width N) [3,1] ⨾ .ifBit 2 (Prog.nop 6) (.prim (.clear 6)) ⨾
    frmL 41 (width N) [6,4]

noncomputable def machine (N : ℕ) := parseM [1,2,3,4] (emit N) (width N) (width N)

theorem shape (N : ℕ) : (emit N).LoopFree ∧ (emit N).CoinFree := by
  exact ⟨⟨lf_frmL ..,⟨trivial,trivial⟩,lf_frmL ..⟩,
    Bool.and_eq_true_iff.mpr ⟨cf_frmL ..,Bool.and_eq_true_iff.mpr ⟨rfl,cf_frmL ..⟩⟩⟩

theorem law (N : ℕ) (t flag c st : W) (ht : t.length ≤ N) (hf : flag.length ≤ N)
    (hc : c.length ≤ N) (hs : st.length ≤ N) :
    (machine N).run (encodeTuple [t,flag,c,st]) =
      PMF.pure (encodeTuple [if hd flag then encodeTuple [c,t] else [],st]) := by
  rw [machine,run_parseM _ (by unfold Reserved; decide) _ (shape ..).1 (shape ..).2 _ _ _ rfl
    (by intro z hz; simp at hz; rcases hz with rfl|rfl|rfl|rfl <;> simp [width] <;> omega)
    (by simp [GGM.length_encodeTuple',width]; omega)]
  congr 1
  change run (emit N) _ 41 = _
  simp only [emit,run_seq]
  rw [run_frmL_full 6 (width N) [3,1] _ (by decide) (by decide) (by
    intro i hi; simp at hi; rcases hi with rfl|rfl <;> simp [ld,updApp,Prim.apply,width] <;> omega)]
  cases b : hd flag <;>
    simp [run_ifBit,ld,updApp,clrL,Prim.apply,Function.update_apply,b,run_nop,run_prim] <;>
    rw [run_frmL_full 41 (width N) [6,4] _ (by decide) (by decide) (by
      intro i hi; simp at hi; rcases hi with rfl|rfl <;> simp [GGM.length_encodeTuple',width] <;> omega)] <;>
    simp [clrL]

theorem cost (N : ℕ) : (machine N).cost ≤ glueBudget N := by
  apply (cost_parseM_le _ (shape N).1 _ _).trans
  apply Nat.mul_le_mul_left; apply Nat.pow_le_pow_left
  simp [emit,pcount,Prog.nop,pcount_frmL,width]; omega

end Foundations.NonceRouteReply
