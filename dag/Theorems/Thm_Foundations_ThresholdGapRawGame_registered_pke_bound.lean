import Definitions.Def_Foundations_ThresholdGapRawGame

open Foundations
open Foundations.ThresholdGapRawGame
open SigabaNeo Cslib Threshold ThresholdGapRawPause ThresholdGapRawDispatch ThresholdGapRawLedger ThresholdGapRawDrive
open ThresholdGapRawChallenge ThresholdGapRawServer ThresholdGapRawPolicy ThresholdGapRawSetup ThresholdGapGames
open GenericThresholdSig (Key iid iid_support)
open GenericThresholdDecC GenericThresholdDecC.Adaptive
open GenericThresholdDec (words sp)
variable (p : ThresholdDec.Params) (b : PKE.Params) (S : Impl SecretSharing.sig) (E : Impl PKE.sig)
open Foundations.ThresholdGapRawGame

theorem Foundations.ThresholdGapRawGame.registered_pke_bound (D : DefaultPair p) (l : ℕ) (L : Finset (Fin p.n)) (hL : L.card<p.t) (k : Word → Run Bool) (j : ℕ)
    (hc : PKE.Correct b E) (width : FixedWidth words (sp p) S (ThresholdDec.IsMsg p) l)
    (leg : Domain p b S) (priv : SecretSharing.Secure (Z:=words) (sp p) S) :
    |(registeredGame p b S E L k j false true).toReal-(registeredGame p b S E L k j true true).toReal|≤loss p b S E D l L k j := by
  sorry
