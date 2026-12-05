import Definitions.Def_Foundations_StreamCipher_Machines

open SigabaNeo Foundations

theorem solution (secBits secBits' seedLen outLen : ℕ) :
    ∃ C : ℕ, ∀ g : Impl PRG.sig, PRG.WellFormed (StreamCipher.prgParams secBits' seedLen outLen) g →
      ∃ impl : Impl Cipher.sig,
        StreamCipher.IsStreamImpl (StreamCipher.params secBits seedLen outLen)
          (StreamCipher.prgParams secBits' seedLen outLen) g impl ∧
        Cipher.cost impl ≤ C * PRG.cost g := by
  refine ⟨StreamCipher.streamC secBits secBits' seedLen outLen + 2, fun g hWF => ?_⟩
  by_cases hL : outLen = 0
  · subst hL
    refine ⟨StreamCipher.zeroImpl g, StreamCipher.isStreamImpl_zeroImpl secBits secBits' seedLen g,
      (StreamCipher.cost_zeroImpl_le g).trans (Nat.mul_le_mul_right _ (by omega))⟩
  · refine ⟨StreamCipher.streamImpl secBits secBits' seedLen outLen g,
      StreamCipher.isStreamImpl_streamImpl secBits secBits' seedLen outLen g hWF (by omega),
      (StreamCipher.cost_streamImpl_le secBits secBits' seedLen outLen g).trans
        (Nat.mul_le_mul_right _ (by omega))⟩
