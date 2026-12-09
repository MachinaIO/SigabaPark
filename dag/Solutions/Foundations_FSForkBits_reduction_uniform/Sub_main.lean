import Definitions.Def_Foundations_FSForkBits

open Foundations SigabaNeo Cslib
open Foundations.ROM Foundations.SigmaProtocol Foundations.FiatShamirROMProgramming Foundations.FiatShamirROMSigning Foundations.FSForgeExtraction Cslib.Probability
open scoped ENNReal

theorem solution {R : Relation} (ps : Signature.Params) (p : SigmaProtocol.Params)
    (I : SigabaNeo.Impl SigmaProtocol.sig) (cap : ℕ) (J : ROMSignature.Implementation) (K : PMF (R.X × R.Y))
    (sk : R.X × R.Y → Word) (kg : KeyLaw ⟨cap,p.chalLen⟩ ps J K sk)
    (sign : SignLaw p I ⟨cap,p.chalLen⟩ ps J K sk) (valid : ∀ xy ∈ K.support, R.rel xy.1 xy.2)
    (δ η : ℝ≥0∞) (unpred : Unpredictable (R := R) p I δ)
    (approx : ∀ xy ∈ K.support, ∀ c, IsChal p c →
      CloseTo (honestGiven p I xy.1 xy.2 c) (simulate p I xy.2 c) η)
    (fits : ∀ xy ∈ K.support, ∀ m, Signature.IsMsg ps m → ∀ ts ∈ (commit p I xy.1 xy.2).support,
      (coordinate m ts.1).length ≤ cap)
    (ver : ∀ xy ∈ K.support, VerifyLaw ps p I xy.2 cap J) (ss : SpecialSound R p I)
    (A : Machine 2) (Q k : ℕ)
    (total : ∀ xy ∈ K.support, (A.machine.runOracle A.time (FSClockedReplay.input ps xy.2)).IsQueryBounded Q)
    (signs : ∀ xy ∈ K.support, OracleComp.IsCostBounded (Sum.elim (fun _ => 0) proofCost)
      (A.machine.runOracle A.time (FSClockedReplay.input ps xy.2)) k)
    (b r : ℕ) (queries : A.time+1 ≤ 2^r) (length : b+r+2 ≤ p.chalLen)
    (inversion : (∑' xy, K xy * extracted ps p I xy.2 cap A).toReal ≤ 1/(2:ℝ)^(2*b+r+4))
    (loss : k*(Q*δ+η) ≤ ENNReal.ofReal (1/(2:ℝ)^(b+2))) :
    prob (ROMSignature.forgeExp ⟨cap,p.chalLen⟩ ps J none A) (Signature.Wins ps) ≤ 1/(2:ℝ)^b := by
  exact FSForkBits.stable ps p I cap J K sk kg sign valid δ η unpred approx fits ver ss A Q k total signs b r queries length inversion loss
