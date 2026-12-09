import Definitions.Def_Foundations_ThresholdGapRawEmbedding

open Foundations
open Foundations.ThresholdGapRawEmbedding
open SigabaNeo Cslib ThresholdGapRawPause ThresholdGapRawDispatch ThresholdGapRawLedger ThresholdGapRawDrive
open ThresholdGapRawChallenge ThresholdGapRawServer ThresholdGapRawPolicy ThresholdGapGames ThresholdGapPivot
open GenericThresholdSig (Key)
variable (p : ThresholdDec.Params) (b : PKE.Params) (S : Impl SecretSharing.sig) (E : Impl PKE.sig)
open Foundations.ThresholdGapRawEmbedding

theorem solution (ks : List Key) (hl : ks.length=p.n) (hk : ∀ v∈ks,v∈(PKE.keyGen b E).support)
    (L : Finset (Fin p.n)) (D : DefaultPair p) (bit : Bool) (A : Run Bool) (j : ℕ)
    (s : State) (hL : L.map (index p.n)=s.corrupt) :
    play p b S E ks L bit (policy p b S E D (GenericThresholdDec.pack ks).1 A j s) =
    (splitRun p (GenericThresholdDecC.implementation p b S E) bit A j (install s (GenericThresholdDec.pack ks))).map Prod.fst := by
  apply Foundations.ThresholdGapRawEmbedding.simulation (ks:=ks) (hl:=hl) (hk:=hk) (L:=L) (D:=D) (bit:=bit) (A:=A) (j:=j) (s:=s) (hL:=hL) <;> assumption
