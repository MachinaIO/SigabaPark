import Definitions.Def_Foundations_ThresholdGapRosterBarrier

open Foundations Foundations.ThresholdGapRosterBarrier
open SigabaNeo Cslib ThresholdGapRawPause ThresholdGapRawPolicy ThresholdGapRawCold ThresholdGapRawBound ThresholdGapRawGame
open ThresholdGapGames GenericThresholdDecC GenericThresholdDecC.Adaptive
open GenericThresholdDec (words sp)
open ThresholdGapRawSecurity (bounded)
variable (p : ThresholdDec.Params) (b : PKE.Params) (S : Impl SecretSharing.sig) (E : Impl PKE.sig)

theorem solution (C e : ℕ) : ∃ n,C*(n+1)^e<ThresholdGapRosterLoss.number n n 0 :=
  Foundations.ThresholdGapRosterBarrier.barrier C e
