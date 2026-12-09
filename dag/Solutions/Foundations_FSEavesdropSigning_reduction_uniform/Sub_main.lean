import Definitions.Def_Foundations_FSEavesdropSigning

open Foundations SigabaNeo Cslib
open Foundations.SigmaProtocol Foundations.ROM Foundations.FiatShamirROMProgramming Foundations.FiatShamirROMSigning Cslib.Probability Foundations.FSEavesdropSigning
open scoped ENNReal

theorem solution {R : Relation} (p : SigmaProtocol.Params) (I : SigabaNeo.Impl SigmaProtocol.sig) (h : ROM.Params) (ps : Signature.Params) (J : ROMSignature.Implementation) (D : PMF (R.X × R.Y)) (sk : R.X × R.Y → Word) (kg : KeyLaw h ps J D sk)
    (sign : SignLaw p I h ps J D sk) (valid : ∀ xy ∈ D.support, R.rel xy.1 xy.2)
    (len : h.outLen=p.chalLen) (δ : ℝ≥0∞) (unpred : Unpredictable (R := R) p I δ)
    (fits : ∀ xy ∈ D.support, ∀ m, Signature.IsMsg ps m → ∀ ts ∈ (commit p I xy.1 xy.2).support,
      (coordinate m ts.1).length ≤ h.maxInput)
    (A : Machine 2) (Q k : ℕ)
    (total : ∀ xy ∈ D.support,
      (A.machine.runOracle A.time (encodeTuple [Signature.paramsWord ps,R.encY xy.2])).IsQueryBounded Q)
    (signs : ∀ xy ∈ D.support, OracleComp.IsCostBounded (Sum.elim (fun _ => 0) proofCost)
      (A.machine.runOracle A.time (encodeTuple [Signature.paramsWord ps,R.encY xy.2])) k) :
    CloseTo (ROMSignature.forgeExp h ps J none A) (game p I h ps J D A) (k*(Q*δ)) := by
  exact FSEavesdropSigning.stable_hybrid p I h ps J D sk kg sign valid len δ unpred fits A Q k total signs
