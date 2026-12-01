import Definitions.Def_Foundations_ThresholdGapRawBound

open Foundations
open Foundations.ThresholdGapRawBound
open SigabaNeo Cslib ThresholdGapGames ThresholdGapPivot ThresholdGapRawPolicy ThresholdGapRawPause
open ThresholdGapRawCold ThresholdGapRawGame GenericThresholdDecC GenericThresholdDecC.Adaptive
open GenericThresholdDec (words sp)
variable (p : ThresholdDec.Params) (b : PKE.Params) (S : Impl SecretSharing.sig) (E : Impl PKE.sig)
open Foundations.ThresholdGapRawBound

theorem Foundations.ThresholdGapRawBound.multi_challenge_pke_reduction (D : DefaultPair p) (l : ℕ) (hc : PKE.Correct b E) (width : FixedWidth words (sp p) S (ThresholdDec.IsMsg p) l)
    (leg : Domain p b S) (priv : SecretSharing.Secure (Z:=words) (sp p) S) (A : Machine 3) :
    |outputsOne (A.runWith (decOracle p (implementation p b S E) false) (ThresholdDec.paramsWord p) {})-
      outputsOne (A.runWith (decOracle p (implementation p b S E) true) (ThresholdDec.paramsWord p) {})|≤
      ∑ j∈Finset.range A.time,envelope p b S E D l (bitProgram p A) j := by
  sorry
