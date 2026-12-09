import Definitions.Def_Foundations_CBC_RedFinal

open SigabaNeo Foundations

theorem solution (secBits secBits' keyLen blockLen maxBlocks : ℕ) :
    ∃ R : ℕ, ∀ A : Machine 1, ∃ B : Bool → Machine 1,
      (∀ b, CBC.ReductionLaw (CBC.params secBits keyLen blockLen maxBlocks)
        (PRPSwitch.bcParams secBits' keyLen blockLen) A b (B b)) ∧
      ∀ b, (B b).cost ≤ R * A.cost := by
  refine ⟨CBCR.RB (CBC.params secBits keyLen blockLen maxBlocks) false blockLen maxBlocks +
    CBCR.RB (CBC.params secBits keyLen blockLen maxBlocks) true blockLen maxBlocks,
    fun A => ⟨fun b => CBCR.machB (CBC.params secBits keyLen blockLen maxBlocks) b blockLen
      maxBlocks A, fun b => ?_, fun b => ?_⟩⟩
  · exact CBCR.reductionLaw_machB _ b blockLen maxBlocks
      (PRPSwitch.bcParams secBits' keyLen blockLen) rfl
      (fun _ h => (CBC.blocks_of_isMsg h).1) (fun _ h => (CBC.blocks_of_isMsg h).2) A
  · refine (CBCR.cost_machB_le _ b blockLen maxBlocks A).trans
      (Nat.mul_le_mul_right _ ?_)
    cases b <;> omega
