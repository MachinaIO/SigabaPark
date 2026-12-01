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

theorem solution (k : ℕ) (j : Fin p.n) (J L : Finset (Fin p.n)) (hj : j∉J) (sub : L⊆J) (side : Bool)
    (A : Policy p) (bit : Bool) (hc : PKE.Correct b E)
    (width : FixedWidth words (sp p) S (ThresholdDec.IsMsg p) k) (leg : Domain p b S) :
    ordinary p b S E k j J L side A bit=game p b S E k (if bit then j.val+1 else j.val) J L side A := by
  apply Foundations.ThresholdGapChosen.embedding (k:=k) (j:=j) (J:=J) (L:=L) (hj:=hj) (sub:=sub) (side:=side) (A:=A) (bit:=bit) (hc:=hc) (width:=width) (leg:=leg) <;> assumption
