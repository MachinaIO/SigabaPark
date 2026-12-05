import Definitions.Def_Foundations_ThresholdGapSmallView

open Foundations
open Foundations.ThresholdGapSmallView
open SigabaNeo ThresholdGapPKEPort
open GenericThresholdDec (sp words)
open Foundations.ThresholdGapSmallView

theorem solution (p : ThresholdDec.Params) (S : Impl SecretSharing.sig)
    (privateShares : SecretSharing.Secure (Z:=words) (sp p) S) (J : Finset (Fin p.n))
    (hj : J.card<p.t) (u v : Word) :
    SecretSharing.sharesAtLaw (Z:=words) (sp p) S u (ThresholdGapPKEEmbedding.ids p J)=
    SecretSharing.sharesAtLaw (Z:=words) (sp p) S v (ThresholdGapPKEEmbedding.ids p J) := by
  apply Foundations.ThresholdGapSmallView.private_view (p:=p) (S:=S) (privateShares:=privateShares) (J:=J) (hj:=hj) (u:=u) (v:=v) <;> assumption
