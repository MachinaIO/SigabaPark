import Definitions.Def_Foundations_NonceSealTape

namespace Foundations.NonceTerminalWire
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Turing ElGamalM GGMHM GlueP NonceSealTape
abbrev W := List Bool
def pass (N : ℕ) : Prog 42 :=
  frmL 41 (width N) [2,3]
theorem pass_lf (N : ℕ) : (pass N).LoopFree := lf_frmL ..
theorem pass_cf (N : ℕ) : (pass N).CoinFree :=
  cf_frmL ..
noncomputable def passM (N : ℕ) := parseM [1,2] (pass N) (width N) (width N)
theorem pass_law (N : ℕ) (st q : W)  (hst : st.length ≤ N) (hq : q.length ≤ N) :
    (passM N).run (encodeTuple [st,q]) = PMF.pure (encodeTuple [q,[]]) := by
  rw [passM,run_parseM _ (by unfold Reserved; decide) _ (pass_lf ..) (pass_cf ..) _ _ _ rfl
    (by intro z hz; simp at hz; rcases hz with rfl|rfl <;> simp [width] <;> omega)
    (by simp [GGM.length_encodeTuple',width]; omega)]
  congr 1
  change run (pass N) _ 41 = _
  simp only [pass,run_seq]
  rw [run_frmL_full 41 (width N) [2,3] _ (by decide) (by decide) (by
    intro i hi; simp at hi; rcases hi with rfl|rfl <;>
      simp [ld,updApp,clrL,Prim.apply,Function.update_apply,GGM.length_encodeTuple',width] <;> omega)]
  simp [updApp,ld,clrL,Prim.apply,Function.update_apply]
theorem pass_cost (N : ℕ)  : (passM N).cost ≤ glueBudget N := by
  apply (cost_parseM_le [1,2] (pass_lf ..) _ _).trans
  apply Nat.mul_le_mul_left; apply Nat.pow_le_pow_left
  simp [pass,pcount,pcount_mvL,pcount_putW,pcount_frmL,width]; omega

def unpack (N : ℕ) : Prog 42 :=
  .prim (.copy 41 2)
theorem unpack_lf (N : ℕ) : (unpack N).LoopFree := trivial
theorem unpack_cf (N : ℕ) : (unpack N).CoinFree :=
  rfl
noncomputable def unpackM (N : ℕ) := parseM [1,2] (unpack N) (width N) (width N)
theorem unpack_law (N : ℕ) (st q : W)  (hst : st.length ≤ N) (hq : q.length ≤ N) :
    (unpackM N).run (encodeTuple [st,q]) = PMF.pure (q) := by
  rw [unpackM,run_parseM _ (by unfold Reserved; decide) _ (unpack_lf ..) (unpack_cf ..) _ _ _ rfl
    (by intro z hz; simp at hz; rcases hz with rfl|rfl <;> simp [width] <;> omega)
    (by simp [GGM.length_encodeTuple',width]; omega)]
  congr 1
theorem unpack_cost (N : ℕ)  : (unpackM N).cost ≤ glueBudget N := by
  apply (cost_parseM_le [1,2] (unpack_lf ..) _ _).trans
  apply Nat.mul_le_mul_left; apply Nat.pow_le_pow_left
  simp [unpack,pcount,pcount_mvL,pcount_putW,pcount_frmL,width]; omega

def after (N : ℕ) : Prog 42 :=
  frmL 41 (width N) [1,2]
theorem after_lf (N : ℕ) : (after N).LoopFree := lf_frmL ..
theorem after_cf (N : ℕ) : (after N).CoinFree :=
  cf_frmL ..
noncomputable def afterM (N : ℕ) := parseM [1] (after N) (width N) (width N)
theorem after_law (N : ℕ) (q : W)  (hq : q.length ≤ N) :
    (afterM N).run (encodeTuple [q]) = PMF.pure (encodeTuple [q,[]]) := by
  rw [afterM,run_parseM _ (by unfold Reserved; decide) _ (after_lf ..) (after_cf ..) _ _ _ rfl
    (by intro z hz; simp at hz; rcases hz with rfl <;> simp [width] <;> omega)
    (by simp [GGM.length_encodeTuple',width]; omega)]
  congr 1
  change run (after N) _ 41 = _
  simp only [after,run_seq]
  rw [run_frmL_full 41 (width N) [1,2] _ (by decide) (by decide) (by
    intro i hi; simp at hi; rcases hi with rfl|rfl <;>
      simp [ld,updApp,clrL,Prim.apply,Function.update_apply,GGM.length_encodeTuple',width] <;> omega)]
  simp [updApp,ld,clrL,Prim.apply,Function.update_apply]
theorem after_cost (N : ℕ)  : (afterM N).cost ≤ glueBudget N := by
  apply (cost_parseM_le [1] (after_lf ..) _ _).trans
  apply Nat.mul_le_mul_left; apply Nat.pow_le_pow_left
  simp [after,pcount,pcount_mvL,pcount_putW,pcount_frmL,width]; omega

end Foundations.NonceTerminalWire
