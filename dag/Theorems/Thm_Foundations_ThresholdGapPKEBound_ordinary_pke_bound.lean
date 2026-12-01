import Definitions.Def_Foundations_ThresholdGapPKEBound

open Foundations
open Foundations.ThresholdGapPKEBound
open SigabaNeo Cslib Threshold ThresholdGapRoster ThresholdGapPKEPort ThresholdGapPKEEmbedding ThresholdGapPKEKeys
open GenericThresholdDecC GenericThresholdDecC.Adaptive
open GenericThresholdDec (words sp)
open GenericThresholdSig (iid)
variable (p : ThresholdDec.Params) (b : PKE.Params) (S : Impl SecretSharing.sig) (E : Impl PKE.sig)
open Foundations.ThresholdGapPKEBound

theorem Foundations.ThresholdGapPKEBound.ordinary_pke_bound (k : ℕ) (L : Finset (Fin p.n)) (hL : L.card<p.t) (m₀ m₁ d : Word) (A : Adversary p.n)
    (hc : PKE.Correct b E) (h₀ : ThresholdDec.IsMsg p m₀) (h₁ : ThresholdDec.IsMsg p m₁) (hd : ThresholdDec.IsAD p d)
    (width : FixedWidth words (sp p) S (ThresholdDec.IsMsg p) k) (leg : Domain p b S)
    (priv : SecretSharing.Secure (Z:=words) (sp p) S) :
    |((real p b S E L m₀ d A).map Prod.fst true).toReal-((real p b S E L m₁ d A).map Prod.fst true).toReal|≤
      ∑ J∈ThresholdGapRosterSum.sets p.n p.t,if L⊆J then
        charge p b S E k J L m₀ d A+charge p b S E k J L m₁ d A else 0 := by
  sorry
