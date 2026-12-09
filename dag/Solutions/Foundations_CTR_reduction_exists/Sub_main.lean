import Definitions.Def_Foundations_CTR_RedFinal

open SigabaNeo Foundations

theorem solution (secBits secBits' keyLen blockLen outLen maxBlocks : ℕ) :
    ∃ R : ℕ, ∀ A : Machine 1, ∃ B : Bool → Machine 1,
      (∀ b, CTR.ReductionLaw (CTR.params secBits keyLen outLen maxBlocks)
        (CTR.prfParams secBits' keyLen blockLen outLen) A b (B b)) ∧
      ∀ b, (B b).cost ≤ R * A.cost := by
  refine ⟨CTRR.RB (CTR.params secBits keyLen outLen maxBlocks) false blockLen outLen maxBlocks +
    CTRR.RB (CTR.params secBits keyLen outLen maxBlocks) true blockLen outLen maxBlocks,
    fun A => ⟨fun b => CTRR.machB (CTR.params secBits keyLen outLen maxBlocks) b blockLen outLen
      maxBlocks A, fun b => ?_, fun b => ?_⟩⟩
  · exact CTRR.reductionLaw_machB _ b blockLen outLen maxBlocks
      (CTR.prfParams secBits' keyLen blockLen outLen) rfl rfl
      (fun _ h => (CTR.blocks_of_isMsg h).1) (fun _ h => (CTR.blocks_of_isMsg h).2) A
  · refine (CTRR.cost_machB_le _ b blockLen outLen maxBlocks A).trans
      (Nat.mul_le_mul_right _ ?_)
    cases b <;> omega
