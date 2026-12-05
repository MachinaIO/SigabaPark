import Definitions.Def_Foundations_ThresholdVESSDealerSound

open Foundations Foundations.ThresholdVESSDealerSound
open SigabaNeo Cslib ROM ThresholdVESSBitPlan ThresholdVESSSimLaw
open ThresholdVESSProgrammedProof ThresholdVESSSaltedChecker
open FiatShamirROMSound (Port marked)
open scoped ENNReal
variable {q P N k d : ℕ} [Fact q.Prime] [NeZero P] (H : Subgroup (ZMod P)ˣ)
  [Module (ZMod q) (Additive H)] [Fintype (Additive H)]
variable (g : Additive H) (pk : Fin N → Additive H) (x : Fin N → ZMod q)

theorem solution (w b n : ℕ) (h : ROM.Params) (hw : P≤2^w) (hg : g≠0) (bits : 2^h.outLen≤q)
    (A : Dealer (N:=N) (k:=k) (d:=d) H) (Q : ℕ) (hq : A.IsQueryBounded Q) :
    (experiment H g pk x w b h A).toOuterMeasure {z | win H g pk x w b n h z.1} ≤ (Q+1:ℕ)*(1/2^h.outLen) :=
  Foundations.ThresholdVESSDealerSound.sound H g pk x w b n h hw hg bits A Q hq
