import Definitions.Def_Foundations_StreamCipher_Post

open SigabaNeo Foundations

theorem Foundations.StreamCipher.secure (secBits secBits' seedLen outLen : ℕ) :
    ∃ C : ℕ, ∀ g : Impl PRG.sig,
      PRG.WellFormed (StreamCipher.prgParams secBits' seedLen outLen) g →
      ∃ impl : Impl Cipher.sig,
        StreamCipher.IsStreamImpl (StreamCipher.params secBits seedLen outLen)
          (StreamCipher.prgParams secBits' seedLen outLen) g impl ∧
        Cipher.cost impl ≤ C * PRG.cost g ∧
        Cipher.Correct (StreamCipher.params secBits seedLen outLen) impl ∧
        ∀ (m : ℕ) (K : StreamCipher.HandlerKit (StreamCipher.params secBits seedLen outLen)
          (StreamCipher.prgParams secBits' seedLen outLen) m),
          PRG.Secure (StreamCipher.prgParams secBits' seedLen outLen) g →
          2 ^ (secBits + 2) * (StreamCipher.redFactor K StreamCipher.postKit false +
            StreamCipher.redFactor K StreamCipher.postKit true) ≤ 2 ^ secBits' →
          Cipher.SemanticallySecure (StreamCipher.params secBits seedLen outLen) impl := by
  sorry
