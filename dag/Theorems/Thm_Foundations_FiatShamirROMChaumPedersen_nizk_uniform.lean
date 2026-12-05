import Definitions.Def_Foundations_FiatShamirROMChaumPedersen

open Foundations SigabaNeo Cslib
open scoped ENNReal

theorem Foundations.FiatShamirROMChaumPedersen.nizk_uniform (P : DLog.ZpParams) (hv : P.Valid)
    (p : SigmaProtocol.Params) (t Q k : ℕ) (hc : 2^p.chalLen ≤ P.q)
    (ht : P.q * 2^p.secBits ≤ 2^t) (A : Machine 2) (input : ROM.Word)
    (total : (A.machine.runOracle A.time input).IsQueryBounded Q)
    (proofs : OracleComp.IsCostBounded (Sum.elim (fun _ => 0) FiatShamirROMProgramming.proofCost)
      (A.machine.runOracle A.time input) k) :
    let I := ChaumPedersen.implementation P p t
    let R := ChaumPedersen.rel P hv
    let h : ROM.Params := ⟨FiatShamirROMChaumPedersen.capacity P,p.chalLen⟩
    SigmaProtocol.cost I ≤ ChaumPedersen.costC * (P.width+t+p.secBits+p.chalLen+1)^4 ∧
    Probability.CloseTo (A.runWith (FiatShamirROMProgramming.handler R p I h false) input ROM.empty)
      (A.runWith (FiatShamirROMProgramming.handler R p I h true) input ROM.empty)
      (k*(Q*FiatShamirROMChaumPedersen.atom P.q t + ((2 : ℝ≥0∞)^p.secBits)⁻¹)) := by sorry
