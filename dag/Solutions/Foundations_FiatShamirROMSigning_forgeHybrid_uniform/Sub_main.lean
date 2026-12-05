import Definitions.Def_Foundations_FiatShamirROMSigning

open Foundations SigabaNeo Cslib
open scoped ENNReal

theorem solution (R : SigmaProtocol.Relation) (p : SigmaProtocol.Params)
    (I : Impl SigmaProtocol.sig) (h : ROM.Params) (ps : Signature.Params) (J : ROMSignature.Implementation)
    (D : PMF (R.X × R.Y)) (sk : R.X × R.Y → ROM.Word)
    (kg : FiatShamirROMSigning.KeyLaw h ps J D sk) (sign : FiatShamirROMSigning.SignLaw p I h ps J D sk)
    (valid : ∀ xy ∈ D.support, R.rel xy.1 xy.2) (len : h.outLen=p.chalLen) (δ η : ℝ≥0∞)
    (unpred : FiatShamirROMProgramming.Unpredictable (R := R) p I δ)
    (approx : ∀ xy ∈ D.support, ∀ c, SigmaProtocol.IsChal p c →
      Probability.CloseTo (SigmaProtocol.honestGiven p I xy.1 xy.2 c) (SigmaProtocol.simulate p I xy.2 c) η)
    (fits : ∀ xy ∈ D.support, ∀ m, Signature.IsMsg ps m → ∀ ts ∈ (SigmaProtocol.commit p I xy.1 xy.2).support,
      (FiatShamirROMProgramming.coordinate m ts.1).length ≤ h.maxInput)
    (A : Machine 2) (Q k : ℕ)
    (total : ∀ xy ∈ D.support,
      (A.machine.runOracle A.time (encodeTuple [Signature.paramsWord ps,R.encY xy.2])).IsQueryBounded Q)
    (signs : ∀ xy ∈ D.support, OracleComp.IsCostBounded (Sum.elim (fun _ => 0) FiatShamirROMProgramming.proofCost)
      (A.machine.runOracle A.time (encodeTuple [Signature.paramsWord ps,R.encY xy.2])) k) :
    Probability.CloseTo (ROMSignature.forgeExp h ps J none A)
      (FiatShamirROMSigning.simulatedGame p I h ps J D A) (k*(Q*δ+η)) := by
  exact FiatShamirROMSigning.stable_hybrid p I h ps J D sk kg sign valid len δ η unpred approx fits A Q k total signs
