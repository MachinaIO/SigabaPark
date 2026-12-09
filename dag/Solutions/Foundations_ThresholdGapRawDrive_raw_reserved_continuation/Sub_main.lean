import Definitions.Def_Foundations_ThresholdGapRawDrive

open Foundations
open Foundations.ThresholdGapRawDrive
open SigabaNeo Cslib ThresholdGapRawPause ThresholdGapRawDispatch ThresholdGapRawLedger ThresholdGapRawServer ThresholdGapGames
open GenericThresholdSig (Key)
variable (p : ThresholdDec.Params) (b : PKE.Params) (S : Impl SecretSharing.sig) (E : Impl PKE.sig)
open Foundations.ThresholdGapRawDrive

theorem solution {α : Type} (ks : List Key) (L U : Finset (Fin p.n)) (tag : Word) (bit : Bool)
    (A : Run α) (s : State) (rep : Represents p L U tag s) :
    (ProbOracleComp.runWith (ThresholdGapRoster.oracle p.t L tag [] (ThresholdGapPKEPort.actual b E (ThresholdGapPKEKeys.sec p ks)))
      (drive p b S E (GenericThresholdDec.pack ks).1 bit A s) U).map Prod.fst =
      (ProbOracleComp.runWith (op p b S E ks bit) A s).map Prod.fst := by
  apply Foundations.ThresholdGapRawDrive.reserved (ks:=ks) (L:=L) (U:=U) (tag:=tag) (bit:=bit) (A:=A) (s:=s) (rep:=rep) <;> assumption
