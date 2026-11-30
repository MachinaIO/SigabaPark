import Definitions.Def_Foundations_NonceCBCHybrids

namespace Foundations.NonceCBCUniform
open SigabaNeo Cslib NonceSealTape NonceCBCHybrids

theorem block_mono (p : NonceCipher.Params) (E : Cipher.Params) (n L e : ℕ) {t u a c : ℕ} (ht : t≤u) (ha : a≤c) :
    blockBudget p E n L t e a≤blockBudget p E n L u e c := by
  have hd := NonceChallengeUniform.mono p E ((L+1)*n) e ht ha
  dsimp only [blockBudget,NonceCBCStrip.factor,NonceCBCStrip.timeCap,NonceCBCStrip.count,
    RejectionForward.work,EncodedPRFForward.cap,MRoutine.queryTime]
  gcongr

noncomputable def stat (n L T : ℕ) : ℝ := 2*((((L*T).choose 2*2+L*T*L:ℕ):ℝ)/2^n)

theorem secure (s : ℕ) (F : PRF.Params) (q : BlockCipher.Params) (E : Cipher.Params) (L : ℕ)
    (I : Impl PRF.sig) (B : Impl BlockCipher.sig) (hw : PRF.WellFormed F I) (hc : BlockCipher.Correct q B)
    (ho : F.outLen=q.blockLen) (hk : E.keyLen=q.keyLen)
    (ml : ∀ m,Cipher.IsMsg E m → CTR.blocks q.blockLen m≤L)
    (md : ∀ m,Cipher.IsMsg E m → CTR.blocks q.blockLen m*q.blockLen=m.length)
    (hf : PRF.Secure F I) (he : BlockCipher.Secure q B)
    (hstat : 9*(2:ℝ)^s*(stat q.blockLen L (2^s))^2≤1)
    (hprf : 36*2^s*NonceCBCMaskHost.workload (NonceCBCKeyWire.params s F q E) E q L (2^s) (B.machine BlockCipher.Alg.enc).cost (2^s)≤2^F.secBits)
    (hbc : 36*2^s*blockBudget (NonceCBCKeyWire.params s F q E) E q.blockLen L (2^s) ((CBCChain.impl E q L B).machine Cipher.Alg.enc).cost (2^s)≤2^q.secBits) :
    NonceCipher.NCPASecure (NonceCBCKeyWire.params s F q E) (NonceCBCCipher.impl s F q E L I B) := by
  intro A
  let p := NonceCBCKeyWire.params s F q E
  let M := NonceCBCCipher.impl s F q E L I B
  let J := CBCChain.impl E q L B
  let real := fun b => outputsOne (NonceCipher.ncpaExp p M b A)
  change (2:ℝ)^s*(real false-real true)^2≤A.cost
  have prob01 (b) : 0≤real b ∧ real b≤1 := by
    unfold real
    rw [MultiKeyChallenge.probability]
    exact ⟨ENNReal.toReal_nonneg,by simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one ((NonceCipher.ncpaExp p M b A).map Prod.fst) [true])⟩
  by_cases hc : A.cost≤2^s
  · have ht := (show A.time≤A.cost from Nat.le_add_right ..).trans hc
    obtain ⟨b,d,k,_,hC,hD,hadv⟩ := bound s F q E L I B hw (by assumption) ho hk ml md A
    let C := NonceCBCMaskHost.challenger p E q L k B b A
    let D := NonceCBCBlockHost.challenger p E J q.blockLen L d A
    let f := outputsOne (PRF.prfExp F (PRF.realFun F I) C)-outputsOne (PRF.prfExp F (PRF.idealFun F) C)
    let e := CBC.bcAdv q B D
    have h₁ : 36*2^s*C.cost≤2^F.secBits :=
      (Nat.mul_le_mul_left _ (hC.trans (NonceChallengeUniform.mono _ _ _ _ ht hc))).trans hprf
    have h₂ : 36*2^s*D.cost≤2^q.secBits :=
      (Nat.mul_le_mul_left _ (hD.trans (block_mono _ _ _ _ _ ht hc))).trans hbc
    have pf : 9*(2:ℝ)^s*(2*|f|)^2≤1 := by
      apply RandomNonceUniform.error_term F.secBits _ _ _ C.cost (by positivity) (by norm_num) (hf C)
      rw [show 9*(2:ℝ)^s*2^2=36*2^s by ring]
      exact_mod_cast h₁
    have bc : 9*(2:ℝ)^s*(2*|e|)^2≤1 := by
      apply RandomNonceUniform.error_term q.secBits _ _ _ D.cost (by positivity) (by norm_num) (he D)
      rw [show 9*(2:ℝ)^s*2^2=36*2^s by ring]
      exact_mod_cast h₂
    have hs : 0≤ stat q.blockLen L A.time := by unfold stat;positivity
    have hm : stat q.blockLen L A.time≤ stat q.blockLen L (2^s) := by unfold stat;gcongr
    have h₃ := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs hm 2) (by positivity : 0≤9*(2:ℝ)^s)).trans hstat
    apply (RandomNonceUniform.three ((2:ℝ)^s) (real false-real true) (2*|f|) (2*|e|) (stat q.blockLen L A.time)
      (by positivity) (by positivity) (by positivity) hs hadv pf bc h₃).trans
    exact_mod_cast A.one_le_cost
  · have hd : |real false-real true|≤1 := abs_le.mpr ⟨by linarith [(prob01 false).1,(prob01 true).2],by linarith [(prob01 false).2,(prob01 true).1]⟩
    have h := pow_le_pow_left₀ (abs_nonneg _) hd 2
    rw [sq_abs,one_pow] at h
    have big : (2:ℝ)^s≤A.cost := by exact_mod_cast Nat.le_of_lt (Nat.lt_of_not_ge hc)
    exact (mul_le_mul_of_nonneg_left h (by positivity : 0≤(2:ℝ)^s)).trans (by simpa using big)

end Foundations.NonceCBCUniform
