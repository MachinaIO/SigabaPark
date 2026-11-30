import Definitions.Def_Foundations_Impl_CBC_Bound
import Definitions.Def_Foundations_CBC_LoopImpl
import Definitions.Def_Foundations_CBC_RedFinal

open SigabaNeo Foundations

theorem solution (secBits secBits' keyLen blockLen maxBlocks : ℕ)
    (bc : Impl BlockCipher.sig)
    (hC : BlockCipher.Correct (PRPSwitch.bcParams secBits' keyLen blockLen) bc) :
    ∃ impl : Impl Cipher.sig,
      CBC.IsCBCImpl (CBC.params secBits keyLen blockLen maxBlocks)
        (PRPSwitch.bcParams secBits' keyLen blockLen) bc impl ∧
      Cipher.cost impl ≤ CBCL.cbcLK (CBC.params secBits keyLen blockLen maxBlocks)
        (PRPSwitch.bcParams secBits' keyLen blockLen) maxBlocks * BlockCipher.cost bc ^ 6 ∧
      Cipher.Correct (CBC.params secBits keyLen blockLen maxBlocks) impl ∧
      (BlockCipher.Secure (PRPSwitch.bcParams secBits' keyLen blockLen) bc →
        2 ^ (secBits + 4) *
            (CBCR.RB (CBC.params secBits keyLen blockLen maxBlocks) false blockLen maxBlocks +
              CBCR.RB (CBC.params secBits keyLen blockLen maxBlocks) true blockLen maxBlocks) ≤
          2 ^ secBits' →
        2 ^ (4 * secBits + 17) * maxBlocks ^ 4 ≤ 2 ^ (2 * blockLen) →
        CPACipher.CPASecure (CBC.params secBits keyLen blockLen maxBlocks) impl) := by
  set p := CBC.params secBits keyLen blockLen maxBlocks
  set pB := PRPSwitch.bcParams secBits' keyLen blockLen
  have hred : ∀ A : Machine 1, ∃ B : Bool → Machine 1,
      (∀ b, CBC.ReductionLaw p pB A b (B b)) ∧
      ∀ b, (B b).cost ≤ (CBCR.RB p false blockLen maxBlocks + CBCR.RB p true blockLen maxBlocks) *
        A.cost := by
    intro A
    refine ⟨fun b => CBCR.machB p b blockLen maxBlocks A, fun b => ?_, fun b => ?_⟩
    · exact CBCR.reductionLaw_machB p b blockLen maxBlocks pB rfl
        (fun _ h => (CBC.blocks_of_isMsg h).1) (fun _ h => (CBC.blocks_of_isMsg h).2) A
    · refine (CBCR.cost_machB_le p b blockLen maxBlocks A).trans (Nat.mul_le_mul_right _ ?_)
      cases b <;> omega
  have himpl : CBC.IsCBCImpl p pB bc (CBCL.cbcLoopImpl p pB maxBlocks bc) :=
    CBCL.isCBCImpl_cbcLoopImpl p pB maxBlocks bc hC rfl
      (fun _ h => (CBC.blocks_of_isMsg h).1) (fun _ h => (CBC.blocks_of_isMsg h).2)
  exact ⟨CBCL.cbcLoopImpl p pB maxBlocks bc, himpl, CBCL.cost_cbcLoopImpl_le p pB maxBlocks bc,
    CBC.correct_params secBits secBits' keyLen blockLen maxBlocks bc _ himpl hC,
    fun hSec hR hn => CBC.secure_params secBits secBits' keyLen blockLen maxBlocks bc _ himpl hC
      hSec _ hR hn hred⟩
