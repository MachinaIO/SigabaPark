import Definitions.Def_Foundations_StreamCipher_Reduction
import Definitions.Def_Foundations_StreamCipher_Post

open SigabaNeo Foundations

/-- **Theorem 3.1 (Boneh–Shoup v0.6, p. 51), closed, with a uniform security loss.** There are
constants `c d` (fixed before every parameter) such that for all `λ λ' ℓ L` the stream cipher over
a well-formed PRG `g` (seed `ℓ` bits, output `L` bits, at `λ'` bits) has an implementation that is
correct and is semantically secure at `λ` bits whenever `g` is a secure PRG at `λ'` bits and
`2^(λ+2) · c · (λ + λ' + ℓ + L + 1)^d ≤ 2^λ'`.

Non-vacuity: `c, d` do not depend on any parameter, so for fixed `λ, ℓ, L` the condition holds for
all large enough `λ'` (the loss is `λ + 2 + log₂ c + d · log₂(λ + λ' + ℓ + L + 1)` bits).
The implementation cost constant `C` (an efficiency claim, not used by the security clause) is
still chosen after the parameters. -/
theorem Foundations.StreamCipher.secure_full_uniform :
    ∃ c d : ℕ, ∀ secBits secBits' seedLen outLen : ℕ, ∃ C : ℕ, ∀ g : Impl PRG.sig,
      PRG.WellFormed (StreamCipher.prgParams secBits' seedLen outLen) g →
      ∃ impl : Impl Cipher.sig,
        StreamCipher.IsStreamImpl (StreamCipher.params secBits seedLen outLen)
          (StreamCipher.prgParams secBits' seedLen outLen) g impl ∧
        Cipher.cost impl ≤ C * PRG.cost g ∧
        Cipher.Correct (StreamCipher.params secBits seedLen outLen) impl ∧
        (PRG.Secure (StreamCipher.prgParams secBits' seedLen outLen) g →
          2 ^ (secBits + 2) * (c * (secBits + secBits' + seedLen + outLen + 1) ^ d) ≤
            2 ^ secBits' →
          Cipher.SemanticallySecure (StreamCipher.params secBits seedLen outLen) impl) := by
  sorry
