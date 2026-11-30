import Definitions.Def_Foundations_Impl_CBC_Bound
import Theorems.Thm_Foundations_CBC_impl_exists

open SigabaNeo Foundations

theorem solution (secBits secBits' keyLen blockLen maxBlocks : ℕ) :
    ∃ K d : ℕ, ∀ bc : Impl BlockCipher.sig,
      BlockCipher.Correct (PRPSwitch.bcParams secBits' keyLen blockLen) bc →
      ∃ impl : Impl Cipher.sig,
        CBC.IsCBCImpl (CBC.params secBits keyLen blockLen maxBlocks)
          (PRPSwitch.bcParams secBits' keyLen blockLen) bc impl ∧
        Cipher.cost impl ≤ K * BlockCipher.cost bc ^ d ∧
        Cipher.Correct (CBC.params secBits keyLen blockLen maxBlocks) impl ∧
        ∀ R : ℕ, (∀ A : Machine 1, ∃ B : Bool → Machine 1,
            (∀ b, CBC.ReductionLaw (CBC.params secBits keyLen blockLen maxBlocks)
              (PRPSwitch.bcParams secBits' keyLen blockLen) A b (B b)) ∧
            ∀ b, (B b).cost ≤ R * A.cost) →
          BlockCipher.Secure (PRPSwitch.bcParams secBits' keyLen blockLen) bc →
          2 ^ (secBits + 4) * R ≤ 2 ^ secBits' →
          2 ^ (4 * secBits + 17) * maxBlocks ^ 4 ≤ 2 ^ (2 * blockLen) →
          CPACipher.CPASecure (CBC.params secBits keyLen blockLen maxBlocks) impl := by
  obtain ⟨K, d, hK⟩ := CBC.impl_exists secBits secBits' keyLen blockLen maxBlocks
  refine ⟨K, d, fun bc hC => ?_⟩
  obtain ⟨impl, himpl, hcost⟩ := hK bc hC
  exact ⟨impl, himpl, hcost,
    CBC.correct_params secBits secBits' keyLen blockLen maxBlocks bc impl himpl hC,
    fun R hred hSec hR hn => CBC.secure_params secBits secBits' keyLen blockLen maxBlocks bc impl
      himpl hC hSec R hR hn hred⟩
