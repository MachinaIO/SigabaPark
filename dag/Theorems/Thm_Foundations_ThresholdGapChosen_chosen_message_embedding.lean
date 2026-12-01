import Definitions.Def_Foundations_ThresholdGapChosen

open Foundations
open Foundations.ThresholdGapChosen
open SigabaNeo Cslib Threshold ThresholdGapRoster ThresholdGapPKEPort ThresholdGapPKEEmbedding
open ThresholdGapPKEKeys (pub sec view keyProgram listDraw keyLaw draw_law key_views)
open GenericThresholdDecC GenericThresholdDecC.Adaptive
open GenericThresholdDec (words sp)
open GenericThresholdSig (Key iid iid_support)
variable (p : ThresholdDec.Params) (b : PKE.Params) (S : Impl SecretSharing.sig) (E : Impl PKE.sig)
open Foundations.ThresholdGapChosen

theorem Foundations.ThresholdGapChosen.chosen_message_embedding (k : ℕ) (j : Fin p.n) (J L : Finset (Fin p.n)) (hj : j∉J) (sub : L⊆J) (side : Bool)
    (A : Policy p) (bit : Bool) (hc : PKE.Correct b E)
    (width : FixedWidth words (sp p) S (ThresholdDec.IsMsg p) k) (leg : Domain p b S) :
    ordinary p b S E k j J L side A bit=game p b S E k (if bit then j.val+1 else j.val) J L side A := by
  sorry
