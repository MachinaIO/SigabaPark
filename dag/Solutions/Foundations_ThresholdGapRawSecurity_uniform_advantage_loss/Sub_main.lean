import Definitions.Def_Foundations_ThresholdGapRawSecurity

open Foundations
open Foundations.ThresholdGapRawSecurity
open SigabaNeo Cslib ThresholdGapRawPause ThresholdGapRawPolicy ThresholdGapRawCold ThresholdGapRawBound ThresholdGapRawGame
open ThresholdGapGames GenericThresholdDecC GenericThresholdDecC.Adaptive
open GenericThresholdDec (words sp)
variable (p : ThresholdDec.Params) (b : PKE.Params) (S : Impl SecretSharing.sig) (E : Impl PKE.sig)
open Foundations.ThresholdGapRawSecurity

theorem solution (D : DefaultPair p) (l : ℕ) (hc : PKE.Correct b E) (width : FixedWidth words (sp p) S (ThresholdDec.IsMsg p) l)
    (leg : Domain p b S) (priv : SecretSharing.Secure (Z:=words) (sp p) S) (A : Machine 3)
    (ε : ℝ) (hε : 0≤ε) (ordinary : ∀ j<A.time,bounded p b S E D l ε (bitProgram p A) j) :
    |outputsOne (A.runWith (decOracle p (implementation p b S E) false) (ThresholdDec.paramsWord p) {})-
      outputsOne (A.runWith (decOracle p (implementation p b S E) true) (ThresholdDec.paramsWord p) {})|≤
      A.time*((2:ℝ)^p.n*(2*p.n*ε)) := by
  apply Foundations.ThresholdGapRawSecurity.security (D:=D) (l:=l) (hc:=hc) (width:=width) (leg:=leg) (priv:=priv) (A:=A) (ε:=ε) (hε:=hε) (ordinary:=ordinary) <;> assumption
