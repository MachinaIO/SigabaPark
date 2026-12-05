import Definitions.Def_Foundations_ThresholdVESSHonestSeed

open Foundations Foundations.ThresholdVESSHonestSeed
open SigabaNeo Cslib Cslib.Probability ROM ThresholdVESSBitPlan ThresholdVESSSimSchedule ThresholdVESSSimLaw
open ThresholdVESSProgrammedProof ThresholdVESSFirstRound ThresholdVESSHonestAffine
open scoped ENNReal
variable {q P N k d : ℕ} [Fact q.Prime] [NeZero P] (H : Subgroup (ZMod P)ˣ)
  [Module (ZMod q) (Additive H)] [Fintype (Additive H)]
variable (g : Additive H) (pk : Fin N → Additive H) (x : Fin N → ZMod q)
variable (a : Fin k → ZMod q) (r : Fin N → Fin d → ZMod q)

theorem solution (w b t n : ℕ) (hw : 2*P≤2^w) (hn : 1<P) (hb : 2*q≤2^b) (hd : q≤2^d) (h : ROM.Params) (s : ROM.State) :
    CloseTo (prover H g pk x a r w b t n h s) (ThresholdVESSSaltedROM.prover H g pk x a r w b n h s)
      ((3*(N*d)+N : ℕ)*((q:ℝ≥0∞)/2^t)) :=
  Foundations.ThresholdVESSHonestSeed.law H g pk x a r w b t n hw hn hb hd h s
