import Definitions.Def_Foundations_StreamCipher_Uniform

open SigabaNeo Foundations

theorem solution :
    ∃ c d : ℕ, ∀ secBits secBits' seedLen outLen : ℕ, ∃ (m : ℕ)
      (K : StreamCipher.HandlerKit (StreamCipher.params secBits seedLen outLen)
        (StreamCipher.prgParams secBits' seedLen outLen) m),
      ∀ b : Bool, StreamCipher.redFactor K StreamCipher.postKit b ≤
        c * (secBits + secBits' + seedLen + outLen + 1) ^ d :=
  ⟨StreamCipher.Uniform.redK, StreamCipher.Uniform.redD, fun secBits secBits' seedLen outLen =>
    ⟨17, StreamCipher.handlerKit secBits secBits' seedLen outLen, fun b =>
      StreamCipher.Uniform.redFactor_handlerKit_le secBits secBits' seedLen outLen b⟩⟩
