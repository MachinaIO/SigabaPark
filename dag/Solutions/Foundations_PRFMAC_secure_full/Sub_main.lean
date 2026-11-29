import Definitions.Def_Foundations_Impl_PRFMAC
import Theorems.Thm_Foundations_PRFMAC_secure
import Theorems.Thm_Foundations_PRFMAC_reduction_exists

open SigabaNeo Foundations

theorem solution (secBits secBits' keyLen inLen outLen : ℕ) :
    ∃ C R : ℕ, ∀ f : Impl PRF.sig, PRF.WellFormed
        (PRFMAC.prfParams secBits' keyLen inLen outLen) f →
      ∃ impl : Impl MAC.sig,
        PRFMAC.IsPRFMacImpl (PRFMAC.params secBits keyLen inLen)
          (PRFMAC.prfParams secBits' keyLen inLen outLen) f impl ∧
        MAC.cost impl ≤ C * PRF.cost f ∧
        MAC.Correct (PRFMAC.params secBits keyLen inLen) impl ∧
        (PRF.Secure (PRFMAC.prfParams secBits' keyLen inLen outLen) f →
          2 ^ (2 * secBits + 2) * R ≤ 2 ^ secBits' → secBits + 1 ≤ outLen →
          MAC.Secure (PRFMAC.params secBits keyLen inLen) impl) := by
  obtain ⟨R, hR⟩ := PRFMAC.reduction_exists secBits secBits' keyLen inLen outLen
  obtain ⟨C, hC⟩ := PRFMAC.secure secBits secBits' keyLen inLen outLen
  refine ⟨C, R, fun f hWF => ?_⟩
  obtain ⟨impl, h1, h2, h3, h4⟩ := hC f hWF
  exact ⟨impl, h1, h2, h3, fun hSec hRb hm => h4 R hR hSec hRb hm⟩
