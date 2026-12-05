import Definitions.Def_Foundations_ThresholdGapRawServer

open Foundations
open Foundations.ThresholdGapRawServer
open SigabaNeo Cslib Threshold ThresholdGapGames GenericThresholdDecC GenericThresholdDecC.Adaptive
open ThresholdGapPKEPort (actual)
open GenericThresholdSig (Key)
variable (p : ThresholdDec.Params) (b : PKE.Params) (S : Impl SecretSharing.sig) (E : Impl PKE.sig)
open Foundations.ThresholdGapRawServer

theorem solution (ks : List Key) (hn : ks.length=p.n) (hk : ∀ k∈ks,k∈(PKE.keyGen b E).support)
    (i : Fin p.n) (c d : Word) (hd : ThresholdDec.IsAD p d) :
    ThresholdDec.dec p (implementation p b S E) (share p.n (GenericThresholdDec.pack ks).2.2 (index p.n i)) c d =
    (ProbOracleComp.runWith (fun z (_ : Unit) => (actual b E (ThresholdGapPKEKeys.sec p ks) z).map (fun w => (w,())))
      (component p b E i c d) ()).map Prod.fst := by
  apply Foundations.ThresholdGapRawServer.raw (ks:=ks) (hn:=hn) (hk:=hk) (i:=i) (c:=c) (d:=d) (hd:=hd) <;> assumption
