import Definitions.Def_Foundations_ThresholdVESSPublicVerify

open Foundations Foundations.ThresholdVESSPublicVerify
open SigabaNeo Cslib ROM ThresholdVESSSimLaw ThresholdVESSBitPlan ThresholdVESSSaltedROM
open ThresholdVESSProgrammedProof ThresholdVESSSaltedChecker
variable {q P N k d : ℕ} [Fact q.Prime] [NeZero P] (H : Subgroup (ZMod P)ˣ)
  [Module (ZMod q) (Additive H)] [Fintype (Additive H)]
variable (g : Additive H) (pk : Fin N → Additive H) (x : Fin N → ZMod q) (B : Board (Additive H) N k d)

/-- Verification queries the ordinary public oracle at the serialized commitment and salt; every honest dealer proof is accepted with probability one and the public query is logged. -/
theorem Foundations.ThresholdVESSPublicVerify.public_hash_verification (a : Fin k → ZMod q) (r : Fin N → Fin d → ZMod q) (w b n : ℕ) (hb : q≤2^b) (hd : q≤2^d)
    (h : ROM.Params) (fit : ThresholdVESSSaltedCompleteness.cap N k d w b n≤h.maxInput) (s : ROM.State)
    (y : Word × ROM.State) (hy : y∈(prover H g pk x a r w b n h s).support) :
    let B := plan g pk x a r
    run H g pk x B w b n h y.1 y.2=PMF.pure (true,record true y.2 (address H g pk x B w b y.1)) := by
  sorry
