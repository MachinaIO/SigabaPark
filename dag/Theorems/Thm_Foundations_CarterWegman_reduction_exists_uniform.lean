import Definitions.Def_Foundations_CW_TapeCost

open SigabaNeo Foundations

/-- The explicit tape relay realizes the reduction law. Its overhead has a uniform
degree bound of 86 in encoded lengths and six in one plus the hash implementation cost.
The PRF security level is absent from the factor. -/
theorem Foundations.CarterWegman.reduction_exists_uniform (pM : MAC.Params) (pF : PRF.Params)
    (k : ℕ) (eps : ℚ) (hImpl : Impl UHF.sig) (A : Machine 1) :
    ∃ B : Machine 1,
      CarterWegman.ReductionLaw pM (CarterWegman.dufParams pM pF k eps) pF hImpl A B ∧
      B.cost ≤ (CWR.Tape.polyFactor 1 * (CWR.Tape.inputSize pM { pF with secBits := 0 } k eps + 1)^86) *
        (UHF.cost hImpl + 1)^6 * A.cost := by
  sorry
