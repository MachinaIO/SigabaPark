import Definitions.Def_Foundations_PRFMAC_TapeRed

open SigabaNeo Foundations

theorem solution (secBits secBits' keyLen inLen outLen : ℕ)
    (A : Machine 1) :
    ∃ B : Machine 1,
      PRFMAC.ReductionLaw (PRFMAC.params secBits keyLen inLen)
        (PRFMAC.prfParams secBits' keyLen inLen outLen) A B ∧
      B.cost ≤ PRFMAC.TapeRed.redFactor secBits keyLen inLen outLen * A.cost ∧
      PRFMAC.TapeRed.redFactor secBits keyLen inLen outLen ≤
        2 ^ 40 * (secBits + keyLen + inLen + outLen + 1) ^ 6 :=
  ⟨PRFMAC.TapeRed.machB secBits keyLen inLen outLen A,
    PRFMAC.TapeRed.reductionLaw_trelay secBits secBits' keyLen inLen outLen A,
    PRFMAC.TapeRed.cost_machB_le secBits keyLen inLen outLen A,
    PRFMAC.TapeRed.redFactor_le secBits keyLen inLen outLen⟩
