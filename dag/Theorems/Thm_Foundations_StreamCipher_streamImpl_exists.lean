import Definitions.Def_Foundations_Impl_StreamCipher

open SigabaNeo Foundations

theorem Foundations.StreamCipher.streamImpl_exists (secBits secBits' seedLen outLen : ℕ) :
    ∃ C : ℕ, ∀ g : Impl PRG.sig, PRG.WellFormed (StreamCipher.prgParams secBits' seedLen outLen) g →
      ∃ impl : Impl Cipher.sig,
        StreamCipher.IsStreamImpl (StreamCipher.params secBits seedLen outLen)
          (StreamCipher.prgParams secBits' seedLen outLen) g impl ∧
        Cipher.cost impl ≤ C * PRG.cost g := by
  sorry
