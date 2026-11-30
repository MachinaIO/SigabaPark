import Definitions.Def_Foundations_FSIdentificationReplay

open Foundations SigabaNeo Cslib
open Foundations.ROM Foundations.SigmaProtocol Foundations.FiatShamirROMProgramming Foundations.FiatShamirROMSigning Foundations.FSIdentificationReplay Foundations.FSReplayBridge Foundations.FSForgeExtraction Cslib.OracleComp
open scoped ENNReal

theorem solution {R : Relation} (ps : Signature.Params) (p : SigmaProtocol.Params) (I : SigabaNeo.Impl SigmaProtocol.sig) (cap : ℕ) (J : ROMSignature.Implementation) (K : PMF (R.X × R.Y))
    (sk : R.X × R.Y → Word) (kg : KeyLaw ⟨cap,p.chalLen⟩ ps J K sk)
    (sign : SignLaw p I ⟨cap,p.chalLen⟩ ps J K sk) (valid : ∀ xy ∈ K.support, R.rel xy.1 xy.2)
    (δ : ℝ≥0∞) (unpred : Unpredictable (R := R) p I δ)
    (fits : ∀ xy ∈ K.support, ∀ m, Signature.IsMsg ps m → ∀ ts ∈ (commit p I xy.1 xy.2).support,
      (coordinate m ts.1).length ≤ cap)
    (ver : ∀ xy ∈ K.support, VerifyLaw ps p I xy.2 cap J) (A : Machine 2) (Q k : ℕ)
    (total : ∀ xy ∈ K.support, (A.machine.runOracle A.time (FSClockedReplay.input ps xy.2)).IsQueryBounded Q)
    (signs : ∀ xy ∈ K.support, IsCostBounded (Sum.elim (fun _ => 0) proofCost)
      (A.machine.runOracle A.time (FSClockedReplay.input ps xy.2)) k) :
    (ROMSignature.forgeExp ⟨cap,p.chalLen⟩ ps J none A).toOuterMeasure {o | Signature.Wins ps o} ≤
      (K.bind fun xy => attack ps p I xy.2 cap A (honest p I xy.1 xy.2)) true + k*(Q*δ) := by
  exact FSIdentificationReplay.stable ps p I cap J K sk kg sign valid δ unpred fits ver A Q k total signs
