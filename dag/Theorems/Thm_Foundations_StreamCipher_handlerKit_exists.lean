import Definitions.Def_Foundations_StreamCipher_Reduction

open SigabaNeo Foundations

theorem Foundations.StreamCipher.handlerKit_exists (secBits secBits' seedLen outLen : ℕ) :
    ∃ m : ℕ, Nonempty (StreamCipher.HandlerKit (StreamCipher.params secBits seedLen outLen)
      (StreamCipher.prgParams secBits' seedLen outLen) m) := by
  sorry
