import Definitions.Def_Foundations_FiatShamirROMProgramming

open Foundations SigabaNeo Cslib
open scoped ENNReal

theorem solution (R : SigmaProtocol.Relation) (p : SigmaProtocol.Params)
    (I : Impl SigmaProtocol.sig) (h : ROM.Params) (len : h.outLen=p.chalLen) (b : ℕ)
    (unpred : FiatShamirROMProgramming.Unpredictable (R := R) p I ((2:ℝ≥0∞)^(2*b))⁻¹)
    (hv : SigmaProtocol.SpecialHVZK R p I)
    (fits : ∀ (x : R.X) (y : R.Y), R.rel x y → ∀ ts ∈ (SigmaProtocol.commit p I x y).support,
      (FiatShamirROMProgramming.address y ts.1).length ≤ h.maxInput)
    (A : Machine 2) (input : ROM.Word) :
    IndistBits b A.cost (outputsOne (A.runWith (FiatShamirROMProgramming.handler R p I h false) input ROM.empty))
      (outputsOne (A.runWith (FiatShamirROMProgramming.handler R p I h true) input ROM.empty)) := by
  exact FiatShamirROMProgramming.exact_bits R p I h len b unpred hv fits A input
