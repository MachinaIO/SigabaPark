import Definitions.Def_Foundations_Impl_StreamCipher

open SigabaNeo Foundations

/-- Uniform implementation cost and security loss for the stream cipher. For fixed target level and lengths the exponential base budget eventually dominates the polynomial loss. -/
theorem Foundations.StreamCipher.secure_full_uniform_poly :
    ∃ K D c d : ℕ, ∀ secBits secBits' seedLen outLen : ℕ, ∀ g : Impl PRG.sig,
      PRG.WellFormed (StreamCipher.prgParams secBits' seedLen outLen) g →
      ∃ impl : Impl Cipher.sig,
        StreamCipher.IsStreamImpl (StreamCipher.params secBits seedLen outLen)
          (StreamCipher.prgParams secBits' seedLen outLen) g impl ∧
        Cipher.cost impl ≤ K * (secBits + secBits' + seedLen + outLen + 1)^D * PRG.cost g ∧
        Cipher.Correct (StreamCipher.params secBits seedLen outLen) impl ∧
        (PRG.Secure (StreamCipher.prgParams secBits' seedLen outLen) g →
          2^(secBits+2) * (c * (secBits + secBits' + seedLen + outLen + 1)^d) ≤ 2^secBits' →
          Cipher.SemanticallySecure (StreamCipher.params secBits seedLen outLen) impl) := by
  sorry
