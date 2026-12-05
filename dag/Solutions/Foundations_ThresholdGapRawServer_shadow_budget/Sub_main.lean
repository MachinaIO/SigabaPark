import Definitions.Def_Foundations_ThresholdGapRawServer

open Foundations
open Foundations.ThresholdGapRawServer
open SigabaNeo Cslib Threshold ThresholdGapGames GenericThresholdDecC GenericThresholdDecC.Adaptive
open ThresholdGapPKEPort (actual)
open GenericThresholdSig (Key)
variable (p : ThresholdDec.Params) (b : PKE.Params) (S : Impl SecretSharing.sig) (E : Impl PKE.sig)
open Foundations.ThresholdGapRawServer

theorem solution (U : Finset (Fin p.n)) (s : State) (tag : Word) (i : Fin p.n)
    (covered : U.map (index p.n)⊆s.corrupt∪s.used tag)
    (hit : tag∈s.challenged) (ok : allowed s p.t tag (index p.n i)) :
    (insert i U).card<p.t ∧ (insert i U).map (index p.n)⊆(next s tag (index p.n i)).corrupt∪(next s tag (index p.n i)).used tag := by
  apply Foundations.ThresholdGapRawServer.budget (U:=U) (s:=s) (tag:=tag) (i:=i) (covered:=covered) (hit:=hit) (ok:=ok) <;> assumption
