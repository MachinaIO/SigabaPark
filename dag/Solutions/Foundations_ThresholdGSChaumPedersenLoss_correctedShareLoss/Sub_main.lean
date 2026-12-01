import Definitions.Def_Foundations_ThresholdGSChaumPedersenLoss

open Foundations Foundations.ThresholdGSChaumPedersenLoss
open SigabaNeo Cslib DLog ROM SigmaProtocol ChaumPedersen FiatShamirROMProgramming Probability
open FiatShamirROMChaumPedersen
open scoped ENNReal

theorem solution (P : ZpParams) (hv : P.Valid) (p : SigmaProtocol.Params) (t : ℕ)
    (hc : 2^p.chalLen≤P.q) (ht : P.q*2^p.secBits≤2^t) (b a : ZMod P.q) (s : ROM.State) :
    let y : (rel P hv).Y := statement b a
    let M := implementation P p t
    let label := (rel P hv).encY y
    CloseTo (real p M ⟨capacity P,p.chalLen⟩ a y s label) (simulated p M y s label)
      (s.table.length * atom P.q t + ((2:ℝ≥0∞)^p.secBits)⁻¹) := by
  exact Foundations.ThresholdGSChaumPedersenLoss.one P hv p t hc ht b a s
