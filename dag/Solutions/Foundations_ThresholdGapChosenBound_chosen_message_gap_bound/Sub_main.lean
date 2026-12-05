import Definitions.Def_Foundations_ThresholdGapChosenBound

open Foundations
open Foundations.ThresholdGapChosenBound
open SigabaNeo Cslib Threshold ThresholdGapRoster ThresholdGapPKEPort ThresholdGapPKEEmbedding
open ThresholdGapPKEKeys (pub sec view)
open GenericThresholdDecC GenericThresholdDecC.Adaptive ThresholdGapChosen
open GenericThresholdDec (words sp)
open GenericThresholdSig (iid)
variable (p : ThresholdDec.Params) (b : PKE.Params) (S : Impl SecretSharing.sig) (E : Impl PKE.sig)
open Foundations.ThresholdGapChosenBound

theorem solution (k : ℕ) (L : Finset (Fin p.n)) (hL : L.card<p.t) (A : Policy p)
    (hc : PKE.Correct b E) (width : FixedWidth words (sp p) S (ThresholdDec.IsMsg p) k)
    (leg : Domain p b S) (priv : SecretSharing.Secure (Z:=words) (sp p) S) :
    |((real p b S E L false A).map Prod.fst true).toReal-((real p b S E L true A).map Prod.fst true).toReal|≤
      ∑ J∈ThresholdGapRosterSum.sets p.n p.t,if L⊆J then
        charge p b S E k J L false A+charge p b S E k J L true A else 0 := by
  apply Foundations.ThresholdGapChosenBound.reduction (k:=k) (L:=L) (hL:=hL) (A:=A) (hc:=hc) (width:=width) (leg:=leg) (priv:=priv) <;> assumption
