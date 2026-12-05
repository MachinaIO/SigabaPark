import Definitions.Def_Foundations_ThresholdGapRawDrive

open Foundations
open Foundations.ThresholdGapRawDrive
open SigabaNeo Cslib ThresholdGapRawPause ThresholdGapRawDispatch ThresholdGapRawLedger ThresholdGapRawServer ThresholdGapGames
open GenericThresholdSig (Key)
variable (p : ThresholdDec.Params) (b : PKE.Params) (S : Impl SecretSharing.sig) (E : Impl PKE.sig)
open Foundations.ThresholdGapRawDrive

theorem solution {α : Type} (ks : List Key) (bit : Bool) (A : Run α) (s : State) :
    (ProbOracleComp.runWith (plain p b E ks) (drive p b S E (GenericThresholdDec.pack ks).1 bit A s) ()).map Prod.fst =
      (ProbOracleComp.runWith (op p b S E ks bit) A s).map Prod.fst := by
  apply Foundations.ThresholdGapRawDrive.unlimited (ks:=ks) (bit:=bit) (A:=A) (s:=s) <;> assumption
