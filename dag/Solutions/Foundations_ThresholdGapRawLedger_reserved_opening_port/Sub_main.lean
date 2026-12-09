import Definitions.Def_Foundations_ThresholdGapRawLedger

open Foundations
open Foundations.ThresholdGapRawLedger
open SigabaNeo Cslib Threshold ThresholdGapGames ThresholdGapPivot ThresholdGapRawServer ThresholdGapRawDispatch
open GenericThresholdDecC (base)
open GenericThresholdSig (Key)
variable (p : ThresholdDec.Params) (b : PKE.Params) (S : Impl SecretSharing.sig) (E : Impl PKE.sig)
open Foundations.ThresholdGapRawLedger

theorem solution (ks : List Key) (L U : Finset (Fin p.n)) (tag pk : Word) (s : State) (bit : Bool) (a : Action p.n)
    (rep : Represents p L U tag s) (ok : permitted p s a) :
    ProbOracleComp.runWith (ThresholdGapRoster.oracle p.t L tag [] (ThresholdGapPKEPort.actual b E (ThresholdGapPKEKeys.sec p ks)))
      (serve p b S E pk bit a) U =
      (ProbOracleComp.runWith (plain p b E ks) (serve p b S E pk bit a) ()).map (fun w => (w.1,debit p b E L U tag a)) := by
  apply Foundations.ThresholdGapRawLedger.port (ks:=ks) (L:=L) (U:=U) (tag:=tag) (pk:=pk) (s:=s) (bit:=bit) (a:=a) (rep:=rep) (ok:=ok) <;> assumption
