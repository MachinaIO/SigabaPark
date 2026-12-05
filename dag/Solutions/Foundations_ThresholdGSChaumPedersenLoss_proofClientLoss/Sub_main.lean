import Definitions.Def_Foundations_ThresholdGSChaumPedersenLoss

open Foundations Foundations.ThresholdGSChaumPedersenLoss
open SigabaNeo Cslib DLog ROM SigmaProtocol ChaumPedersen FiatShamirROMProgramming Probability
open FiatShamirROMChaumPedersen
open scoped ENNReal

theorem solution (P : ZpParams) (hv : P.Valid) (p : SigmaProtocol.Params) (t : ℕ)
    (hc : 2^p.chalLen≤P.q) (ht : P.q*2^p.secBits≤2^t) (A : Machine 2) (x : Word) (k : ℕ)
    (hk : OracleComp.IsCostBounded (Sum.elim (fun _ => 0) proofCost) (A.machine.runOracle A.time x) k) :
    let R := rel P hv
    let M := implementation P p t
    let h : ROM.Params := ⟨capacity P,p.chalLen⟩
    CloseTo (A.runWith (handler R p M h false) x empty) (A.runWith (handler R p M h true) x empty)
      (k*(A.time*atom P.q t+((2:ℝ≥0∞)^p.secBits)⁻¹)) := by
  exact Foundations.ThresholdGSChaumPedersenLoss.transcript P hv p t hc ht A x k hk
