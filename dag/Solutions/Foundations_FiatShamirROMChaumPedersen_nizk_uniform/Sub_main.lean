import Definitions.Def_Foundations_FiatShamirROMChaumPedersen

open Foundations SigabaNeo Cslib
open scoped ENNReal

theorem solution (P : DLog.ZpParams) (hv : P.Valid)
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
      (k*(Q*FiatShamirROMChaumPedersen.atom P.q t + ((2 : ℝ≥0∞)^p.secBits)⁻¹)) := by
  refine ⟨ChaumPedersen.cost_bound P p t hv, FiatShamirROMProgramming.transcript_error _ _ _ _ rfl _
    (FiatShamirROMChaumPedersen.unpredictable P hv p t hc) _ ?_ ?_ A input Q k total proofs⟩
  · intro x y xy c cvalid event
    exact ((ChaumPedersen.properties P hv p t _ hc ht (ChaumPedersen.laws P p t hv hc)).2.2.2
      x y xy c cvalid event).2
  · exact fun x y _ ts hts => FiatShamirROMChaumPedersen.fits P hv p t hc x y ts hts
