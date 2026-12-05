import Definitions.Def_Foundations_FiatShamirROMProgramming

open Foundations SigabaNeo Cslib
open scoped ENNReal

theorem solution (R : SigmaProtocol.Relation) (p : SigmaProtocol.Params) (I : Impl SigmaProtocol.sig)
    (h : ROM.Params) (len : h.outLen=p.chalLen) (δ : ℝ≥0∞)
    (unpred : FiatShamirROMProgramming.Unpredictable (R := R) p I δ) (hv : SigmaProtocol.SpecialHVZK R p I)
    (fits : ∀ (x : R.X) (y : R.Y), R.rel x y → ∀ ts ∈ (SigmaProtocol.commit p I x y).support,
      (FiatShamirROMProgramming.address y ts.1).length ≤ h.maxInput)
    (A : Machine 2) (input : ROM.Word) (Q k : ℕ)
    (total : (A.machine.runOracle A.time input).IsQueryBounded Q)
    (proofs : OracleComp.IsCostBounded (Sum.elim (fun _ => 0) FiatShamirROMProgramming.proofCost)
      (A.machine.runOracle A.time input) k) :
    Probability.CloseTo (A.runWith (FiatShamirROMProgramming.handler R p I h false) input ROM.empty)
      (A.runWith (FiatShamirROMProgramming.handler R p I h true) input ROM.empty) (k*(Q*δ)) := by
  simpa using FiatShamirROMProgramming.transcript_error R p I h len δ unpred 0
    (fun x y xy c hc => by rw [hv.2 x y xy c hc]; exact Probability.CloseTo.refl _)
    fits A input Q k total proofs
