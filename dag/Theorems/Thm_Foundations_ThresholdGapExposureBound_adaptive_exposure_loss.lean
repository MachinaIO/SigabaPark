import Definitions.Def_Foundations_ThresholdGapExposureBound

open Foundations Foundations.ThresholdGapExposureBound
open SigabaNeo Cslib ThresholdGapRawPause ThresholdGapRawPolicy ThresholdGapRawCold ThresholdGapRawBound ThresholdGapRawGame
open ThresholdGapGames GenericThresholdDecC GenericThresholdDecC.Adaptive
open GenericThresholdDec (words sp)
open ThresholdGapRawSecurity (bounded)
variable (p : ThresholdDec.Params) (b : PKE.Params) (S : Impl SecretSharing.sig) (E : Impl PKE.sig)

/-- Raw adaptive threshold decryption with at most u further exposures at accepted setups has roster loss bounded by (u+1)(n+1)^u. -/
theorem Foundations.ThresholdGapExposureBound.adaptive_exposure_loss (D : DefaultPair p) (l u : ℕ) (hc : PKE.Correct b E) (width : FixedWidth words (sp p) S (ThresholdDec.IsMsg p) l)
    (leg : Domain p b S) (priv : SecretSharing.Secure (Z:=words) (sp p) S) (A : Machine 3)
    (ε : ℝ) (hε : 0≤ε) (tests : ∀ j<A.time,bounded p b S E D l ε (bitProgram p A) j)
    (opens : ∀ j<A.time,reachable p u (bitProgram p A) j) :
    |outputsOne (A.runWith (decOracle p (implementation p b S E) false) (ThresholdDec.paramsWord p) {})-
      outputsOne (A.runWith (decOracle p (implementation p b S E) true) (ThresholdDec.paramsWord p) {})|≤
      A.time*((((u+1)*(p.n+1)^u : ℕ):ℝ)*(2*p.n*ε)) := by
  sorry
