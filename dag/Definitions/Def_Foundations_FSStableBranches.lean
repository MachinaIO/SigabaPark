import Definitions.Def_Foundations_FSNativeBranches

/-! # Stable ROM signature and identification bounds with serialized guest runs
The two signature runs share their signing bank and guest coins. The identification
game uses one serialized run. The cache, fork scheduler and verifier are stateful
experiment handlers. The bounds charge the signing-programming and transcript errors. -/
namespace Foundations.FSStableBranches
open SigabaNeo Cslib ROM SigmaProtocol FiatShamirROMProgramming FiatShamirROMSigning
open FSSignatureReplay FSReplayBridge FSClockedReplay Probability
open Cslib.Crypto.Protocols.SigmaProtocol.ForkingReduction
open scoped ENNReal Real

variable {R : Relation} (ps : Signature.Params) (p : SigmaProtocol.Params)
    (I : SigabaNeo.Impl SigmaProtocol.sig) 

open FSForgeExtraction OracleComp
noncomputable def score (y : R.Y) (cap : ℕ) (A : Machine 2) :=
  (FSNativeBranches.extractor ps p I y cap A (bank p A (simSource p I y))).toOuterMeasure
    {v | ∃ w, v=some w ∧ R.IsWitWord w y}

theorem score_eq (y : R.Y) (cap : ℕ) (A : Machine 2) :
    score ps p I y cap A=extracted ps p I y cap A := by
  unfold score extracted
  have e : FSNativeBranches.extractor ps p I y cap A (bank p A (simSource p I y))=extraction ps p I y cap A := by
    rw [FSNativeBranches.extractor,FSNativeBranches.forks_eq,extraction,invert]
    apply congrArg (PMF.bind _);funext v;cases v <;> rfl
  rw [e]

theorem signature (cap : ℕ) (J : ROMSignature.Implementation) (K : PMF (R.X × R.Y))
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
      (A.machine.runOracle A.time (FSClockedReplay.input ps xy.2)) k) :
    (ROMSignature.forgeExp ⟨cap,p.chalLen⟩ ps J none A).toOuterMeasure {o | Signature.Wins ps o} ≤
      (∑' xy, K xy * ENNReal.ofReal ((A.time+1 : ℕ)/(2:ℝ)^p.chalLen +
        √((A.time+1 : ℕ)*(score ps p I xy.2 cap A).toReal))) + k*(Q*δ+η) := by
  simp only [score_eq]
  exact FSForgeExtraction.stable ps p I cap J K sk kg sign valid δ η unpred approx fits ver ss A Q k total signs

theorem identification (cap : ℕ) (J : ROMSignature.Implementation) (K : PMF (R.X × R.Y))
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
      (K.bind fun xy => FSNativeBranches.identify ps p I xy.2 cap A (honest p I xy.1 xy.2)) true + k*(Q*δ) := by
  simp only [FSNativeBranches.id_eq]
  exact FSIdentificationReplay.stable ps p I cap J K sk kg sign valid δ unpred fits ver A Q k total signs
end Foundations.FSStableBranches
