import Definitions.Def_Foundations_LamportEntryU
import Definitions.Def_Foundations_NonceChallengeReply

namespace Foundations.NonceStrideXor
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing ElGamalM GlueP GGMHM NonceSealTape

def code (N : ℕ) : Prog 42 := .prim (.carry OTP.xorOp 3 2) ⨾ frmL 41 (width N) [3]
theorem flags (N : ℕ) : (code N).LoopFree ∧ (code N).CoinFree :=
  ⟨⟨trivial,lf_frmL ..⟩,Bool.and_eq_true_iff.mpr ⟨rfl,cf_frmL ..⟩⟩
noncomputable def machine (N : ℕ) := parseM [1,2,3] (code N) (width N) (width N)
noncomputable def impl (N : ℕ) : Impl Cipher.sig where
  machine _ := machine N
  deterministic _ _ := LamportEntryU.det_parse _ _ _ _ (flags ..).2

theorem law (p : Cipher.Params) (N : ℕ) (a m : W) (hp : (Cipher.paramsWord p).length≤N)
    (ha : a.length≤N) (hm : m.length≤N) :
    Cipher.enc p (impl N) a m=PMF.pure (OTP.xorWord m a) := by
  rw [Cipher.enc,Glue.out1_eq_map _ _ rfl]
  change ((machine N).run _).map _=_
  rw [machine,run_parseM _ (by unfold Reserved;decide) _ (flags N).1 (flags N).2 _ _ _ rfl
    (by intro z hz;simp at hz;rcases hz with rfl|rfl|rfl <;> simp [width] <;> omega)
    (by simp [width,GGM.length_encodeTuple'];omega),PMF.pure_map]
  simp only [code,run_seq,run_prim]
  rw [run_frmL 41 (width N) [3] _ (by decide) (by decide) (by simp [Prim.apply,ld,updApp,width,length_carryOp];omega)]
  simp [ld,updApp,Prim.apply,OTP.xorWord,PRFMAC.dec1_encodeTuple_single]

theorem cost (N : ℕ) : (machine N).cost≤glueBudget N := by
  apply (cost_parseM_le _ (flags ..).1 _ _).trans
  apply Nat.mul_le_mul_left;apply Nat.pow_le_pow_left
  simp [code,pcount,pcount_frmL,width];omega

end Foundations.NonceStrideXor
