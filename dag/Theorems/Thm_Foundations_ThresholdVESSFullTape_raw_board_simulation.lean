import Definitions.Def_Foundations_ThresholdVESSFullTape

open Foundations Foundations.ThresholdVESSFullTape
open SigabaNeo Cslib Cslib.Probability RSAHashWires RSAHashStages ShamirRoot ThresholdVESSSimSchedule
open ThresholdVESSNormalize ThresholdVESSRawWires
open scoped ENNReal
variable {q P N k d : ℕ} [Fact q.Prime] [NeZero P]
variable (H : Subgroup (ZMod P)ˣ) [Module (ZMod q) (Additive H)]
variable (g : Additive H) (pk : Fin N → Additive H) (x : Fin N → ZMod q) (B : ThresholdVESSBitPlan.Board (Additive H) N k d)

/-- The single tape parses the original modular-subgroup dealer board and simulates the serialized interactive proof transcript for a fixed common challenge, with finite-precision error at most (3Nd+N)q/2^t. -/
theorem Foundations.ThresholdVESSFullTape.raw_board_simulation [Fintype (Additive H)] (w b t : ℕ) (hw : 2*P≤2^w) (hn : 1<P) (hb : 2*q≤2^b) (c : ZMod q) :
    CloseTo ((fullTape P k d w b t x).run (encodeTuple (fields H g pk B w b c)))
      ((ThresholdVESSSigma.simulate g pk x B c).map (ThresholdVESSSimLaw.output H g pk x B w b c))
      ((3*(N*d)+N : ℕ)*((q:ℝ≥0∞)/2^t)) := by
  sorry
