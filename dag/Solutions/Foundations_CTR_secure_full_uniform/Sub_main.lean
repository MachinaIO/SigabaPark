import Definitions.Def_Foundations_Impl_CTR
import Definitions.Def_Foundations_CTR_Impl
import Definitions.Def_Foundations_CTR_RedFinal
import Definitions.Def_Foundations_Impl_CarterWegmanPoly

open SigabaNeo Foundations

theorem solution (secBits secBits' keyLen blockLen outLen maxBlocks : ℕ)
    (f : Impl PRF.sig)
    (hWF : PRF.WellFormed (CTR.prfParams secBits' keyLen blockLen outLen) f) :
    ∃ impl : Impl Cipher.sig,
      CTR.IsCTRImpl (CTR.params secBits keyLen outLen maxBlocks)
        (CTR.prfParams secBits' keyLen blockLen outLen) f impl ∧
      Cipher.cost impl ≤ CTRI.ctrK (CTR.params secBits keyLen outLen maxBlocks)
        (CTR.prfParams secBits' keyLen blockLen outLen) maxBlocks * PRF.cost f ^ maxBlocks ∧
      Cipher.Correct (CTR.params secBits keyLen outLen maxBlocks) impl ∧
      (PRF.Secure (CTR.prfParams secBits' keyLen blockLen outLen) f →
        2 ^ (secBits + 4) *
            (CTRR.RB (CTR.params secBits keyLen outLen maxBlocks) false blockLen outLen maxBlocks +
              CTRR.RB (CTR.params secBits keyLen outLen maxBlocks) true blockLen outLen
                maxBlocks) ≤ 2 ^ secBits' →
        2 ^ (4 * secBits + 15) * maxBlocks ^ 2 ≤ 2 ^ (2 * blockLen) →
        CPACipher.CPASecure (CTR.params secBits keyLen outLen maxBlocks) impl) := by
  set p := CTR.params secBits keyLen outLen maxBlocks
  set pF := CTR.prfParams secBits' keyLen blockLen outLen
  have hdet := fun k x => CarterWegmanPoly.eval_pure pF f k x
  have himpl : CTR.IsCTRImpl p pF f (CTRI.ctrImpl p pF maxBlocks f) :=
    CTRI.isCTRImpl_ctrImpl p pF maxBlocks f hWF rfl
      (fun _ h => (CTR.blocks_of_isMsg h).1) (fun _ h => (CTR.blocks_of_isMsg h).2)
  have hred : ∀ A : Machine 1, ∃ B : Bool → Machine 1,
      (∀ b, CTR.ReductionLaw p pF A b (B b)) ∧
      ∀ b, (B b).cost ≤ (CTRR.RB p false blockLen outLen maxBlocks +
        CTRR.RB p true blockLen outLen maxBlocks) * A.cost := by
    intro A
    refine ⟨fun b => CTRR.machB p b blockLen outLen maxBlocks A, fun b => ?_, fun b => ?_⟩
    · exact CTRR.reductionLaw_machB p b blockLen outLen maxBlocks pF rfl rfl
        (fun _ h => (CTR.blocks_of_isMsg h).1) (fun _ h => (CTR.blocks_of_isMsg h).2) A
    · refine (CTRR.cost_machB_le p b blockLen outLen maxBlocks A).trans
        (Nat.mul_le_mul_right _ ?_)
      cases b <;> omega
  exact ⟨CTRI.ctrImpl p pF maxBlocks f, himpl, CTRI.cost_ctrImpl_le p pF maxBlocks f,
    CTR.correct_params secBits secBits' keyLen blockLen outLen maxBlocks f _ himpl hWF hdet,
    fun hSec hR hn => CTR.secure_params secBits secBits' keyLen blockLen outLen maxBlocks f _
      himpl hWF hdet hSec _ hR hn hred⟩
