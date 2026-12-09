import Definitions.Def_Foundations_ThresholdGapRosterBarrier

open Foundations Foundations.ThresholdGapRosterBarrier
open SigabaNeo Cslib ThresholdGapRawPause ThresholdGapRawPolicy ThresholdGapRawCold ThresholdGapRawBound ThresholdGapRawGame
open ThresholdGapGames GenericThresholdDecC GenericThresholdDecC.Adaptive
open GenericThresholdDec (words sp)
open ThresholdGapRawSecurity (bounded)
variable (p : ThresholdDec.Params) (b : PKE.Params) (S : Impl SecretSharing.sig) (E : Impl PKE.sig)

/-- For every coefficient and every fixed degree there is a population whose full-threshold roster count exceeds that polynomial. -/
theorem Foundations.ThresholdGapRosterBarrier.enumeration_obstruction (C e : ℕ) : ∃ n,C*(n+1)^e<ThresholdGapRosterLoss.number n n 0 := by
  sorry
