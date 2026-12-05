import Definitions.Def_Foundations_ThresholdGapRosterLoss

open Foundations
open Foundations.ThresholdGapRosterLoss
open SigabaNeo Cslib ThresholdGapPKEPort ThresholdGapChosen ThresholdGapChosenBound
open GenericThresholdDecC GenericThresholdDecC.Adaptive
open GenericThresholdDec (words sp)
open Foundations.ThresholdGapRosterLoss

theorem solution (p : ThresholdDec.Params) (b : PKE.Params) (S : Impl SecretSharing.sig) (E : Impl PKE.sig) (k : ℕ)
    (L : Finset (Fin p.n)) (hL : L.card<p.t) (A : Policy p) (ε : ℝ) (hε : 0≤ε)
    (hc : PKE.Correct b E) (width : FixedWidth words (sp p) S (ThresholdDec.IsMsg p) k) (leg : Domain p b S)
    (priv : SecretSharing.Secure (Z:=words) (sp p) S)
    (bound : ∀ J : Finset (Fin p.n),L⊆J → J.card<p.t → ∀ j∉J,∀ side : Bool,
      |(ordinary p b S E k j J L side A false true).toReal-(ordinary p b S E k j J L side A true true).toReal|≤ε) :
    |((real p b S E L false A).map Prod.fst true).toReal-((real p b S E L true A).map Prod.fst true).toReal|≤
      (number p.n p.t L.card : ℝ)*(2*p.n*ε) := by
  apply Foundations.ThresholdGapRosterLoss.loss (p:=p) (b:=b) (S:=S) (E:=E) (k:=k) (L:=L) (hL:=hL) (A:=A) (ε:=ε) (hε:=hε) (hc:=hc) (width:=width) (leg:=leg) (priv:=priv) (bound:=bound) <;> assumption
