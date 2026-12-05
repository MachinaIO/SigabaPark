import Theorems.Thm_Foundations_StreamCipher_secure
import Theorems.Thm_Foundations_StreamCipher_handlerKit_uniform

open SigabaNeo Foundations

theorem solution :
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
  obtain ⟨c, d, hK⟩ := Foundations.StreamCipher.handlerKit_uniform
  refine ⟨2 * c, d, fun secBits secBits' seedLen outLen => ?_⟩
  obtain ⟨m, K, hb⟩ := hK secBits secBits' seedLen outLen
  obtain ⟨C, hC⟩ := Foundations.StreamCipher.secure secBits secBits' seedLen outLen
  refine ⟨C, fun g hWF => ?_⟩
  obtain ⟨impl, himpl, hcost, hcor, hsec⟩ := hC g hWF
  refine ⟨impl, himpl, hcost, hcor, fun hS hF => hsec m K hS (le_trans ?_ hF)⟩
  refine Nat.mul_le_mul_left _ ?_
  have h0 := hb false
  have h1 := hb true
  have e : 2 * c * (secBits + secBits' + seedLen + outLen + 1) ^ d =
      c * (secBits + secBits' + seedLen + outLen + 1) ^ d +
        c * (secBits + secBits' + seedLen + outLen + 1) ^ d := by ring
  omega
