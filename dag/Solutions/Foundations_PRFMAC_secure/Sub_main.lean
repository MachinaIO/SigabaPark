import Definitions.Def_Foundations_Impl_PRFMAC
import Theorems.Thm_Foundations_PRFMAC_macImpl_exists
import Theorems.Thm_Foundations_PRFMAC_eval_pure

open SigabaNeo Foundations

theorem solution (secBits secBits' keyLen inLen outLen : ℕ) :
    ∃ C : ℕ, ∀ f : Impl PRF.sig, PRF.WellFormed
        (PRFMAC.prfParams secBits' keyLen inLen outLen) f →
      ∃ impl : Impl MAC.sig,
        PRFMAC.IsPRFMacImpl (PRFMAC.params secBits keyLen inLen)
          (PRFMAC.prfParams secBits' keyLen inLen outLen) f impl ∧
        MAC.cost impl ≤ C * PRF.cost f ∧
        MAC.Correct (PRFMAC.params secBits keyLen inLen) impl ∧
        ∀ R : ℕ, (∀ A : Machine 1, ∃ B : Machine 1,
            PRFMAC.ReductionLaw (PRFMAC.params secBits keyLen inLen)
              (PRFMAC.prfParams secBits' keyLen inLen outLen) A B ∧
              B.cost ≤ R * A.cost) →
          PRF.Secure (PRFMAC.prfParams secBits' keyLen inLen outLen) f →
          2 ^ (2 * secBits + 2) * R ≤ 2 ^ secBits' → secBits + 1 ≤ outLen →
          MAC.Secure (PRFMAC.params secBits keyLen inLen) impl := by
  obtain ⟨C, hC⟩ := PRFMAC.macImpl_exists secBits secBits' keyLen inLen outLen
  refine ⟨C, fun f hWF => ?_⟩
  obtain ⟨impl, himpl, hcost⟩ := hC f hWF
  have hdet := fun k x => PRFMAC.eval_pure (PRFMAC.prfParams secBits' keyLen inLen outLen) f k x
  refine ⟨impl, himpl, hcost, PRFMAC.correct_of_isPRFMacImpl _ _ f impl himpl hdet,
    fun R hred hSec hR hm => ?_⟩
  exact PRFMAC.secure_params secBits secBits' keyLen inLen outLen f impl himpl hWF hdet hSec R hR
    hm hred
