import Definitions.Def_Foundations_ThresholdVESSSaltedChecker

open Foundations Foundations.ThresholdVESSSaltedChecker
open SigabaNeo Cslib ROM ThresholdVESSBitPlan ThresholdVESSSimSchedule ThresholdVESSSimLaw
open ThresholdVESSProgrammedProof ThresholdVESSSaltedROM
variable {q P N k d : ℕ} [Fact q.Prime] [NeZero P] (H : Subgroup (ZMod P)ˣ)
  [Module (ZMod q) (Additive H)] [Fintype (Additive H)]
variable (g : Additive H) (pk : Fin N → Additive H) (x : Fin N → ZMod q) (B : Board (Additive H) N k d)

/-- The public verifier parses the salted proof, looks up the full commitment address and accepts every honest dealer output. -/
theorem Foundations.ThresholdVESSSaltedChecker.encoded_proof_verification (a : Fin k → ZMod q) (r : Fin N → Fin d → ZMod q) (w b n : ℕ) (hb : q≤2^b) (hd : q≤2^d)
    (h : ROM.Params) (fit : ThresholdVESSSaltedCompleteness.cap N k d w b n≤h.maxInput) (s : ROM.State)
    (y : Word × ROM.State) (hy : y∈(prover H g pk x a r w b n h s).support) :
    verify H g pk x (plan g pk x a r) w b n h y.2 y.1=true := by
  sorry
