import Definitions.Def_Foundations_PairingTwistLinear

open Foundations Foundations.PairingTwistLinear
open Pairing ThresholdBLSTwistCurve QuadraticPairingCipher
variable (P : Certified.Params)
local instance : Fact P.val.p.Prime := ⟨(Params.primes_of_check P.property.1).1⟩

theorem solution : TwistLaw P := by
  apply PairingTwistLinear.law <;> assumption
