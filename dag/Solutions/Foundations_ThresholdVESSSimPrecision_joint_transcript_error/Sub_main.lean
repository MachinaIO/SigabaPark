import Definitions.Def_Foundations_ThresholdVESSSimPrecision

open Foundations
open Foundations.ThresholdVESSSimPrecision
open Cslib Cslib.Probability Cslib.Probability.PMF Cslib.Crypto.Protocols.SigmaProtocol
open ThresholdVESSSimSchedule ThresholdVESSSimLaw ThresholdVESSBitPlan ElGamalStatementSigma
open scoped ENNReal
variable {q N d k P : ℕ} [Fact q.Prime] [NeZero P]
variable (H : Subgroup (ZMod P)ˣ) [Module (ZMod q) (Additive H)] [Fintype (Additive H)]
variable (g : Additive H) (pk : Fin N → Additive H) (x : Fin N → ZMod q) (B : Board (Additive H) N k d)
open Foundations.ThresholdVESSSimPrecision

theorem solution (w b t : ℕ) (hw : P<2^w) (hn : 1<P) (hb : 2*q≤2^b) (c : ZMod q) :
    CloseTo ((machine q P N d w b t).run (input H g pk x B w b c))
      ((ThresholdVESSSigma.simulate g pk x B c).map (output H g pk x B w b c))
      ((3*(N*d)+N : ℕ)*((q:ℝ≥0∞)/2^t)) := by
  exact Foundations.ThresholdVESSSimPrecision.close H g pk x B w b t hw hn hb c
