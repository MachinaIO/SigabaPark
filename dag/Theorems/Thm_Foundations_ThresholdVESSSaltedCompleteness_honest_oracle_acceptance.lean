import Definitions.Def_Foundations_ThresholdVESSSaltedCompleteness

open Foundations Foundations.ThresholdVESSSaltedCompleteness
open SigabaNeo Cslib Cslib.Probability.PMF ROM ThresholdVESSBitPlan ThresholdVESSProgrammedProof
open ThresholdVESSFirstRound ThresholdVESSSaltedROM ThresholdVESSSimSchedule ElGamalStatementSigma
open RSAHashStages (bytes enc_len)
variable {q P N k d : ℕ} [Fact q.Prime] [NeZero P] (H : Subgroup (ZMod P)ˣ)
  [Module (ZMod q) (Additive H)] [Fintype (Additive H)]
variable (g : Additive H) (pk : Fin N → Additive H) (x : Fin N → ZMod q)

/-- Every output of the honest prover contains an accepting VESS transcript for the challenge stored at its encoded commitment and salt, provided the public oracle admits the stated address width. -/
theorem Foundations.ThresholdVESSSaltedCompleteness.honest_oracle_acceptance (a : Fin k → ZMod q) (r : Fin N → Fin d → ZMod q) (w b n : ℕ) (hd : q≤2^d)
    (h : ROM.Params) (fit : cap N k d w b n≤h.maxInput) (s : ROM.State) (y : Word × ROM.State)
    (hy : y∈(prover H g pk x a r w b n h s).support) :
    let B := plan g pk x a r
    ∃ salt ch v, salt.length=n ∧ v∈(ThresholdVESSSigma.simulate g pk x B (ThresholdVESSSaltedROM.challenge q ch)).support ∧
      ThresholdVESSSigma.accepts g pk x B (ThresholdVESSSaltedROM.challenge q ch) v ∧
      let raw := ThresholdVESSSimLaw.output H g pk x B w b (ThresholdVESSSaltedROM.challenge q ch) v
      y.1=reply salt raw ∧ (addr (ThresholdVESSSaltedROM.statement H g pk x w b B) (head raw) salt).length≤h.maxInput ∧
      y.2.table.lookup (addr (ThresholdVESSSaltedROM.statement H g pk x w b B) (head raw) salt)=some ch := by
  sorry
