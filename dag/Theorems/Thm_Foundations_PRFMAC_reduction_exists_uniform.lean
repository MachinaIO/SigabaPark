import Definitions.Def_Foundations_PRFMAC_TapeRed

open SigabaNeo Foundations

/-- Uniform form of `Foundations.PRFMAC.reduction_exists` (Boneh–Shoup Theorem 6.2): no
existential constant. Every MAC adversary `A` has a PRF adversary with the reduction law and cost
at most `redFactor λ κ n m · cost A`, the named factor of the tape relay
(`Def_Foundations_PRFMAC_TapeRed`), which is at most `2^40 (λ + κ + n + m + 1)^6`. -/
theorem Foundations.PRFMAC.reduction_exists_uniform (secBits secBits' keyLen inLen outLen : ℕ)
    (A : Machine 1) :
    ∃ B : Machine 1,
      PRFMAC.ReductionLaw (PRFMAC.params secBits keyLen inLen)
        (PRFMAC.prfParams secBits' keyLen inLen outLen) A B ∧
      B.cost ≤ PRFMAC.TapeRed.redFactor secBits keyLen inLen outLen * A.cost ∧
      PRFMAC.TapeRed.redFactor secBits keyLen inLen outLen ≤
        2 ^ 40 * (secBits + keyLen + inLen + outLen + 1) ^ 6 := by
  sorry
