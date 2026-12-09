import Definitions.Def_Foundations_FSAdaptiveBits

open Foundations
open Cslib SigabaNeo ROM SigmaProtocol FiatShamirROMProgramming FiatShamirROMComputational FSAdaptiveHybrid FSOnePortClient
open scoped ENNReal
open Foundations.FSAdaptiveBits

theorem solution (R : Relation) (p : SigmaProtocol.Params) (I : SigabaNeo.Impl SigmaProtocol.sig) (h : ROM.Params) (w : Word) (K : Parts) (A : Machine 2) (Q k : ℕ) (len : h.outLen=p.chalLen)
    (δ : ℝ≥0∞) (unpred : Unpredictable (R := R) p I δ)
    (fits : ∀ (x : R.X) (y : R.Y), R.rel x y → ∀ ts ∈ (commit p I x y).support,(address y ts.1).length≤h.maxInput)
    (total : (A.machine.runOracle A.time w).IsQueryBounded Q)
    (proofs : OracleComp.IsCostBounded (Sum.elim (fun _ => 0) proofCost)
      (A.machine.runOracle A.time w) (2^k))
    (ok : Laws R p I h K (FSRandomDispatch.machine k 0 A).time) (security : SpecialCHVZK R p I) :
    (Crypto.Game.advantage (observed A w (handler R p I h false)) (observed A w (handler R p I h true)) : ℝ≥0∞) ≤
      (2^k : ℕ)*(Q*δ)+(2^k : ℕ)*ENNReal.ofReal (Real.sqrt ((adversary w K A k).cost/(2:ℝ)^p.secBits)) := by
  apply FSAdaptiveBits.bound <;> assumption
