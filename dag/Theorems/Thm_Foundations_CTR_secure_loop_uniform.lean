import Definitions.Def_Foundations_CTR_RedFinal

open SigabaNeo Foundations

/-- CTR security with a fixed PRF cost exponent. For fixed target parameters, the reduction overhead is independent of the base security level. -/
theorem Foundations.CTR.secure_loop_uniform : ∃ K D : ℕ, ∀ (s t k n m L : ℕ) (f : Impl PRF.sig),
    PRF.WellFormed (CTR.prfParams t k n m) f →
    ∃ c : Impl Cipher.sig, CTR.IsCTRImpl (CTR.params s k m L) (CTR.prfParams t k n m) f c ∧
      Cipher.cost c ≤ K*((Cipher.paramsWord (CTR.params s k m L)).length+(PRF.paramsWord (CTR.prfParams t k n m)).length+k+n+m+L+1)^D*(PRF.cost f)^6 ∧ Cipher.Correct (CTR.params s k m L) c ∧
      (PRF.Secure (CTR.prfParams t k n m) f → 2^(s+4)*((CTRR.RB (CTR.params s k m L) false n m L+CTRR.RB (CTR.params s k m L) true n m L)) ≤ 2^t →
        2^(4*s+15)*L^2 ≤ 2^(2*n) → CPACipher.CPASecure (CTR.params s k m L) c) := by
  sorry
