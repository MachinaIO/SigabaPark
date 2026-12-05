import Definitions.Def_Foundations_ThresholdGSProofVectorLoss

open Foundations Foundations.ThresholdGSProofVectorLoss
open SigabaNeo Cslib ROM DLog SigmaProtocol ChaumPedersen FiatShamirROMProgramming
open FiatShamirROMChaumPedersen ThresholdGSChaumPedersenLoss Probability
open scoped ENNReal

theorem solution (P : ZpParams) (hv : P.Valid) (p : SigmaProtocol.Params) (t : ℕ)
    (hc : 2^p.chalLen≤P.q) (ht : P.q*2^p.secBits≤2^t) (b : ZMod P.q)
    (xs : List (ZMod P.q)) (s : ROM.State) (Q : ℕ) (cap : s.table.length+xs.length≤Q) :
    CloseTo (batch (issue P hv p t false b) xs s) (batch (issue P hv p t true b) xs s)
      (xs.length*(Q*atom P.q t+((2:ℝ≥0∞)^p.secBits)⁻¹)) := by
  exact Foundations.ThresholdGSProofVectorLoss.vector P hv p t hc ht b xs s Q cap
