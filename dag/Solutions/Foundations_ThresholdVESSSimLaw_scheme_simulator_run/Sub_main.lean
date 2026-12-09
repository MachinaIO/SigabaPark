import Definitions.Def_Foundations_ThresholdVESSSimLaw

open Foundations
open Foundations.ThresholdVESSSimLaw
open SigabaNeo Cslib Cslib.Probability.PMF ThresholdVESSSimSchedule ThresholdElGamalFull ThresholdVESSBitPlan
open ThresholdVESSSimBatch (bases)
open PrimeShamirTapeSchemes (pack)
variable {q N d k P : ℕ} [Fact q.Prime] [NeZero P]
variable (H : Subgroup (ZMod P)ˣ) [Module (ZMod q) (Additive H)]
variable (g : Additive H) (pk : Fin N → Additive H) (x : Fin N → ZMod q) (B : Board (Additive H) N k d)
open Foundations.ThresholdVESSSimLaw

theorem solution (w b t : ℕ) (hw : P<2^w) (hn : 1<P) (hb : 2*q≤2^b) (c : ZMod q) :
    (machine q P N d w b t).run (input H g pk x B w b c)=
      (LinearSigma.draws q t (count (Coin N d))).map (fun r =>
        output H g pk x B w b c (transcript H g pk x B c (r ∘ idx _))) := by
  exact Foundations.ThresholdVESSSimLaw.execution H g pk x B w b t hw hn hb c
