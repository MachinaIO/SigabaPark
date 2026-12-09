import Definitions.Def_Foundations_Impl_CBC_Bound

open Foundations SigabaNeo

/-- CBC security with polynomial implementation and reduction cost coefficients. For fixed target parameters, the reduction overhead is independent of the base security level. -/
theorem Foundations.CBC.secure_full_uniform_poly : ∃ K D R E : ℕ, ∀ (s t k n L : ℕ) (bc : Impl BlockCipher.sig),
    BlockCipher.Correct (PRPSwitch.bcParams t k n) bc →
    ∃ c : Impl Cipher.sig, CBC.IsCBCImpl (CBC.params s k n L) (PRPSwitch.bcParams t k n) bc c ∧
      Cipher.cost c ≤ K*(s+t+k+n+L+1)^D*(BlockCipher.cost bc)^6 ∧
      Cipher.Correct (CBC.params s k n L) c ∧
      (BlockCipher.Secure (PRPSwitch.bcParams t k n) bc →
        2^(s+4)*(R*(s+k+n+L+1)^E) ≤ 2^t →
        2^(4*s+17)*L^4 ≤ 2^(2*n) → CPACipher.CPASecure (CBC.params s k n L) c) := by
  sorry
