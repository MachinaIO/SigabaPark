import Definitions.Def_Foundations_NonceChallengeSecurity

namespace Foundations.NonceChallengeUniform
open SigabaNeo Cslib CSM NonceSealTape NonceChallengeHost NonceChallengeSecurity
open NonceDerivedCipher (params)

theorem mono (p : NonceCipher.Params) (E : Cipher.Params) (R e : ℕ) {t u a c : ℕ} (ht : t≤u) (ha : a≤c) :
    budget p E t R e a≤budget p E u R e c := by
  dsimp only [budget,NonceChallengeAdaptive.workload,NonceChallengeExchange.scale,NonceChallengeWire.span,
    NonceChallengeWire.budget,NonceChallengeGate.budget,NonceChallengeGate.inputCap,NonceChallengeGate.count,
    NonceQueryAdmission.blockCount,NonceChallengeGate.capacity,NonceChallengeReply.budget,NonceSealEncrypt.factor,
    glueBudget,width,Carry.onFirstFactor]
  gcongr

theorem ss_mono (p : NonceCipher.Params) (E : Cipher.Params) (R e : ℕ) {t u a c : ℕ} (ht : t≤u) (ha : a≤c) :
    ssBudget p E t R e a≤ssBudget p E u R e c :=
  Nat.mul_le_mul (MultiKeyUniform.mono E R e (mono p E R e ht ha)) (mono p E R e ht ha)

theorem zero (p : NonceCipher.Params) (M : Impl NonceCipher.sig) (A : Machine 1) (hz : A.time=0) :
    NonceCipher.ncpaExp p M false A = NonceCipher.ncpaExp p M true A := by
  unfold NonceCipher.ncpaExp Machine.runWith
  rw [hz]
  rfl

set_option maxHeartbeats 800000 in
theorem secure (s : ℕ) (F : PRF.Params) (E : Cipher.Params) (I : Impl PRF.sig) (J : Impl Cipher.sig)
    (hw : PRF.WellFormed F I) (hk : F.outLen=E.keyLen) (det : (J.machine Cipher.Alg.enc).Deterministic)
    (hf : PRF.Secure F I) (he : Cipher.SemanticallySecure E J)
    (hprf : 36*2^s*budget (params s F E) E (2^s) F.outLen (J.machine Cipher.Alg.enc).cost (2^s)≤2^F.secBits)
    (hss : 9*2^s*(2^s)^2*ssBudget (params s F E) E (2^s) (J.machine Cipher.Alg.enc).time (J.machine Cipher.Alg.enc).cost (2^s)≤2^E.secBits) :
    NonceCipher.NCPASecure (params s F E) (NonceDerivedCipher.impl s F E I J det) := by
  intro A
  let p := params s F E
  let M := NonceDerivedCipher.impl s F E I J det
  let real := fun b => outputsOne (NonceCipher.ncpaExp p M b A)
  change (2:ℝ)^s*(real false-real true)^2≤A.cost
  have prob01 (b) : 0≤real b ∧ real b≤1 := by
    unfold real
    rw [MultiKeyChallenge.probability]
    exact ⟨ENNReal.toReal_nonneg,by simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one ((NonceCipher.ncpaExp p M b A).map Prod.fst) [true])⟩
  by_cases hc : A.cost≤2^s
  · by_cases hz : A.time=0
    · have eq : real false=real true := congrArg outputsOne (zero p M A hz)
      simp [eq]
    have ht := (show A.time≤A.cost from Nat.le_add_right ..).trans hc
    obtain ⟨b,j,hB,hC,hadv⟩ := bound s F E I J hw hk det A (Nat.pos_of_ne_zero hz)
    let B := machine p E J F.outLen true b A
    let C := NonceChallengeSchedule.single p E J A j
    let f := outputsOne (PRF.prfExp F (PRF.realFun F I) B)-outputsOne (PRF.prfExp F (PRF.idealFun F) B)
    let e := outputsOne (Cipher.ssExp E J false C)-outputsOne (Cipher.ssExp E J true C)
    have h₁ : 36*2^s*B.cost≤2^F.secBits :=
      (Nat.mul_le_mul_left _ (hB.trans (mono _ _ _ _ ht hc))).trans hprf
    have h₂ : 9*2^s*A.time^2*C.cost≤2^E.secBits :=
      (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ht 2)) (hC.trans (ss_mono _ _ _ _ ht hc))).trans hss
    have pf : 9*(2:ℝ)^s*(2*|f|)^2≤1 := by
      apply RandomNonceUniform.error_term F.secBits _ _ _ B.cost (by positivity) (by norm_num) (hf B)
      rw [show 9*(2:ℝ)^s*2^2=36*2^s by ring]
      exact_mod_cast h₁
    have ss : 9*(2:ℝ)^s*((A.time:ℝ)*|e|)^2≤1 := by
      apply RandomNonceUniform.error_term E.secBits _ _ _ C.cost (by positivity) (by positivity) (he C)
      exact_mod_cast h₂
    apply (RandomNonceUniform.three ((2:ℝ)^s) (real false-real true) 0 (2*|f|) ((A.time:ℝ)*|e|)
      (by positivity) (by simp) (by positivity) (by positivity) (by simpa using hadv) (by simp) pf ss).trans
    exact_mod_cast A.one_le_cost
  · have hd : |real false-real true|≤1 := abs_le.mpr ⟨by linarith [(prob01 false).1,(prob01 true).2],by linarith [(prob01 false).2,(prob01 true).1]⟩
    have h := pow_le_pow_left₀ (abs_nonneg _) hd 2
    rw [sq_abs,one_pow] at h
    have big : (2:ℝ)^s≤A.cost := by exact_mod_cast Nat.le_of_lt (Nat.lt_of_not_ge hc)
    exact (mul_le_mul_of_nonneg_left h (by positivity : 0≤(2:ℝ)^s)).trans (by simpa using big)

end Foundations.NonceChallengeUniform
