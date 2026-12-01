import Definitions.Def_Foundations_ThresholdGapRawDispatch

open Foundations
open Foundations.ThresholdGapRawDispatch
open SigabaNeo Cslib Threshold ThresholdGapGames ThresholdGapPivot ThresholdGapRawServer
open GenericThresholdDecC (implementation)
open GenericThresholdSig (Key)
variable (p : ThresholdDec.Params) (b : PKE.Params) (S : Impl SecretSharing.sig) (E : Impl PKE.sig)
open Foundations.ThresholdGapRawDispatch

theorem solution (ks : List Key) (hn : ks.length=p.n) (hk : ∀ k∈ks,k∈(PKE.keyGen b E).support)
    (bit : Bool) (z : Query) (s : State) :
    (op p b S E ks bit z s).map (fun a => (a.1,install a.2 (GenericThresholdDec.pack ks))) =
      decOracle p (implementation p b S E) bit z (install s (GenericThresholdDec.pack ks)) := by
  apply Foundations.ThresholdGapRawDispatch.registered (ks:=ks) (hn:=hn) (hk:=hk) (bit:=bit) (z:=z) (s:=s) <;> assumption
