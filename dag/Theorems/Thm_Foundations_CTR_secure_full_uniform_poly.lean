import Definitions.Def_Foundations_Impl_CTR

open SigabaNeo Foundations

/-- CTR security with a fixed PRF cost exponent and polynomial reduction loss. For fixed target parameters, the reduction overhead is independent of the base security level. -/
theorem Foundations.CTR.secure_full_uniform_poly : ∃ K D R E : ℕ, ∀ (s t k n m L : ℕ) (f : Impl PRF.sig),
    PRF.WellFormed (CTR.prfParams t k n m) f →
    ∃ c : Impl Cipher.sig, CTR.IsCTRImpl (CTR.params s k m L) (CTR.prfParams t k n m) f c ∧
      Cipher.cost c ≤ K*(s+t+k+n+m+L+1)^D*(PRF.cost f)^6 ∧ Cipher.Correct (CTR.params s k m L) c ∧
      (PRF.Secure (CTR.prfParams t k n m) f → 2^(s+4)*(R*(s+k+n+m+L+1)^E) ≤ 2^t →
        2^(4*s+15)*L^2 ≤ 2^(2*n) → CPACipher.CPASecure (CTR.params s k m L) c) := by
  sorry
