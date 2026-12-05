import Definitions.Def_Foundations_ThresholdVESSExactBarrier

open Foundations Foundations.ThresholdVESSExactBarrier
open SigabaNeo Cslib Cslib.Probability.PMF ROM ThresholdVESSBitPlan ThresholdVESSSimSchedule ThresholdVESSSimLaw
open ThresholdVESSFirstRound ThresholdVESSProgrammedProof
variable {q P N k d : ℕ} [Fact q.Prime] [NeZero P] (H : Subgroup (ZMod P)ˣ)
  [Module (ZMod q) (Additive H)] [Fintype (Additive H)]
variable (g : Additive H) (pk : Fin N → Additive H) (x : Fin N → ZMod q)
variable (a : Fin k → ZMod q) (r : Fin N → Fin d → ZMod q)

/-- A bounded fair-bit machine cannot realize the exact ideal salted prover over the ternary field when one aggregate encryption opening is zero and the hash address fits. -/
theorem Foundations.ThresholdVESSExactBarrier.ternary_honest_prover_obstruction {P N k d : ℕ} [NeZero P] (H : Subgroup (ZMod P)ˣ) [Module (ZMod 3) (Additive H)] [Fintype (Additive H)]
    (g : Additive H) (pk : Fin N → Additive H) (x : Fin N → ZMod 3) (a : Fin k → ZMod 3) (r : Fin N → Fin d → ZMod 3)
    (w b n : ℕ) (hb : 3≤2^b) (hd : 3≤2^d) (i : Fin N) (opening : fold d (r i)=0) (h : ROM.Params) (st : ROM.State)
    (fit : ThresholdVESSSaltedCompleteness.cap N k d w b n≤h.maxInput) (M : Machine) (input : Word) (decode : Word → Word × ROM.State) :
    (M.run input).map decode≠ThresholdVESSSaltedROM.prover H g pk x a r w b n h st := by
  sorry
