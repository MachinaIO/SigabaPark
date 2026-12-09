import Definitions.Def_Foundations_ThresholdGapRawSecurity

open Foundations
open Foundations.ThresholdGapRawSecurity
open SigabaNeo Cslib ThresholdGapRawPause ThresholdGapRawPolicy ThresholdGapRawCold ThresholdGapRawBound ThresholdGapRawGame
open ThresholdGapGames GenericThresholdDecC GenericThresholdDecC.Adaptive
open GenericThresholdDec (words sp)
variable (p : ThresholdDec.Params) (b : PKE.Params) (S : Impl SecretSharing.sig) (E : Impl PKE.sig)
open Foundations.ThresholdGapRawSecurity

theorem Foundations.ThresholdGapRawSecurity.empty_challenge_domains (I : Impl ThresholdDec.sig) (noPair : ¬Nonempty (DefaultPair p)) :
    decOracle p I false=decOracle p I true := by
  sorry
