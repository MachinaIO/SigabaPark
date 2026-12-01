import Definitions.Def_Foundations_ThresholdGapPKEKeys

open Foundations
open Foundations.ThresholdGapPKEKeys
open SigabaNeo Cslib Threshold ThresholdGapRoster ThresholdGapPKEPort ThresholdGapPKEEmbedding
open GenericThresholdDecC GenericThresholdDecC.Adaptive
open GenericThresholdDec (words sp)
open GenericThresholdSig (Key iid iid_support)
variable (p : ThresholdDec.Params) (b : PKE.Params) (S : Impl SecretSharing.sig) (E : Impl PKE.sig)
open Foundations.ThresholdGapPKEKeys

theorem Foundations.ThresholdGapPKEKeys.fresh_key_embedding (k : ℕ) (j : Fin p.n) (J L : Finset (Fin p.n)) (hj : j∉J) (sub : L⊆J) (m d : Word)
    (A : Adversary p.n) (bit : Bool) (hc : PKE.Correct b E)
    (hm : ThresholdDec.IsMsg p m) (hd : ThresholdDec.IsAD p d)
    (width : FixedWidth words (sp p) S (ThresholdDec.IsMsg p) k) (leg : Domain p b S) :
    ordinary p b S E k j J L m d A bit=game p b S E k (if bit then j.val+1 else j.val) J L m d A := by
  sorry
