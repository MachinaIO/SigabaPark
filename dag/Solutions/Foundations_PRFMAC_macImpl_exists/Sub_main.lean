import Definitions.Def_Foundations_PRFMAC_Machines

open SigabaNeo Foundations

theorem solution (secBits secBits' keyLen inLen outLen : ℕ) :
    ∃ C : ℕ, ∀ f : Impl PRF.sig, PRF.WellFormed
        (PRFMAC.prfParams secBits' keyLen inLen outLen) f →
      ∃ impl : Impl MAC.sig,
        PRFMAC.IsPRFMacImpl (PRFMAC.params secBits keyLen inLen)
        (PRFMAC.prfParams secBits' keyLen inLen outLen) f impl ∧ MAC.cost impl ≤ C * PRF.cost f :=
  ⟨PRFMAC.macC secBits secBits' keyLen inLen outLen, fun f hWF =>
    ⟨PRFMAC.macImpl secBits secBits' keyLen inLen outLen f,
      PRFMAC.isPRFMacImpl_macImpl secBits secBits' keyLen inLen outLen f hWF,
      PRFMAC.cost_macImpl_le secBits secBits' keyLen inLen outLen f⟩⟩
