import Definitions.Def_Foundations_ThresholdGapSmallView

open Foundations
open Foundations.ThresholdGapSmallView
open SigabaNeo ThresholdGapPKEPort
open GenericThresholdDec (sp words)
open Foundations.ThresholdGapSmallView

theorem Foundations.ThresholdGapSmallView.small_coalition_privacy (p : ThresholdDec.Params) (S : Impl SecretSharing.sig)
    (privateShares : SecretSharing.Secure (Z:=words) (sp p) S) (J : Finset (Fin p.n))
    (hj : J.card<p.t) (u v : Word) :
    SecretSharing.sharesAtLaw (Z:=words) (sp p) S u (ThresholdGapPKEEmbedding.ids p J)=
    SecretSharing.sharesAtLaw (Z:=words) (sp p) S v (ThresholdGapPKEEmbedding.ids p J) := by
  sorry
