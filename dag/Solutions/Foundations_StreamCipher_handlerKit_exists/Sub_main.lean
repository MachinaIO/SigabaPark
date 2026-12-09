import Definitions.Def_Foundations_StreamCipher_Handler

open SigabaNeo Foundations

theorem solution (secBits secBits' seedLen outLen : ℕ) :
    ∃ m : ℕ, Nonempty (StreamCipher.HandlerKit (StreamCipher.params secBits seedLen outLen)
      (StreamCipher.prgParams secBits' seedLen outLen) m) :=
  ⟨17, ⟨StreamCipher.handlerKit secBits secBits' seedLen outLen⟩⟩
