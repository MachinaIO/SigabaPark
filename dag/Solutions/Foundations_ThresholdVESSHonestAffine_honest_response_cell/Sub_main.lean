import Definitions.Def_Foundations_ThresholdVESSHonestAffine

open Foundations Foundations.ThresholdVESSHonestAffine
open Cslib Cslib.Probability.PMF ElGamalStatementSigma SigmaCompose ThresholdVESSBitPlan
open ThresholdVESSFirstRound ThresholdVESSSimSchedule ThresholdVESSSimLaw
variable {q P N k d : ℕ} [Fact q.Prime] [NeZero P]
variable (H : Subgroup (ZMod P)ˣ) [Module (ZMod q) (Additive H)] [Fintype (Additive H)]
variable (g : Additive H) (pk : Fin N → Additive H) (x : Fin N → ZMod q)
variable (a : Fin k → ZMod q) (r : Fin N → Fin d → ZMod q)

theorem solution (strategy : Strategy (Additive H) q N d) (good : strategy∈(first g pk x a r).support)
    (c : ZMod q) (j : Coin N d) :
    (ThresholdSpanPivotTape.cell q).M.run (ThresholdSpanPivotTape.arg 1 c (-(slope x a r j)) (scalarAt H (answer strategy 0) j))=
      PMF.pure (CurveField.word q (scalarAt H (answer strategy c) j).val) :=
  Foundations.ThresholdVESSHonestAffine.clocked H g pk x a r strategy good c j
