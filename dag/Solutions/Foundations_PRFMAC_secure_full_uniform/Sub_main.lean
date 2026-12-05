import Definitions.Def_Foundations_PRFMAC_Machines
import Definitions.Def_Foundations_PRFMAC_TapeRed
import Definitions.Def_Foundations_Impl_CarterWegmanPoly

open SigabaNeo Foundations

theorem solution (secBits secBits' keyLen inLen outLen : ℕ)
    (f : Impl PRF.sig) (hWF : PRF.WellFormed (PRFMAC.prfParams secBits' keyLen inLen outLen) f) :
    ∃ impl : Impl MAC.sig,
      PRFMAC.IsPRFMacImpl (PRFMAC.params secBits keyLen inLen)
        (PRFMAC.prfParams secBits' keyLen inLen outLen) f impl ∧
      MAC.cost impl ≤ PRFMAC.macC secBits secBits' keyLen inLen outLen * PRF.cost f ∧
      MAC.Correct (PRFMAC.params secBits keyLen inLen) impl ∧
      PRFMAC.TapeRed.redFactor secBits keyLen inLen outLen ≤
        2 ^ 40 * (secBits + keyLen + inLen + outLen + 1) ^ 6 ∧
      (PRF.Secure (PRFMAC.prfParams secBits' keyLen inLen outLen) f →
        2 ^ (2 * secBits + 2) * PRFMAC.TapeRed.redFactor secBits keyLen inLen outLen ≤
          2 ^ secBits' →
        secBits + 1 ≤ outLen → MAC.Secure (PRFMAC.params secBits keyLen inLen) impl) := by
  have himpl := PRFMAC.isPRFMacImpl_macImpl secBits secBits' keyLen inLen outLen f hWF
  have hdet := fun k x => CarterWegmanPoly.eval_pure (PRFMAC.prfParams secBits' keyLen inLen outLen) f k x
  refine ⟨PRFMAC.macImpl secBits secBits' keyLen inLen outLen f, himpl,
    PRFMAC.cost_macImpl_le secBits secBits' keyLen inLen outLen f,
    PRFMAC.correct_of_isPRFMacImpl _ _ f _ himpl hdet,
    PRFMAC.TapeRed.redFactor_le secBits keyLen inLen outLen, fun hSec hR hm => ?_⟩
  exact PRFMAC.secure_params secBits secBits' keyLen inLen outLen f _ himpl hWF hdet hSec
    (PRFMAC.TapeRed.redFactor secBits keyLen inLen outLen) hR hm (fun A =>
      ⟨PRFMAC.TapeRed.machB secBits keyLen inLen outLen A,
        PRFMAC.TapeRed.reductionLaw_trelay secBits secBits' keyLen inLen outLen A,
        PRFMAC.TapeRed.cost_machB_le secBits keyLen inLen outLen A⟩)
