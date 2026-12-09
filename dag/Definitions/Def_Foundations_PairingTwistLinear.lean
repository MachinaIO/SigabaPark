import Definitions.Def_Foundations_ThresholdBLSTwistGenerator
import Definitions.Def_Foundations_BLSExchangePrivacy

/-! # Certified raw twist arithmetic for exchange and functional encryption -/
namespace Foundations.PairingTwistLinear
open Pairing ThresholdBLSTwistCurve QuadraticPairingCipher
variable (P : Certified.Params)
local instance : Fact P.val.p.Prime := ⟨(Params.primes_of_check P.property.1).1⟩
private theorem residue (n : ℕ) :
    n • generator P = (n % P.val.q) • generator P := by
  conv_lhs => rw [←Nat.mod_add_div n P.val.q,add_nsmul,mul_nsmul,order]; simp
theorem law : TwistLaw P := by
  intro a b t
  unfold rightMix PairingFunctionalEvaluation.twist BLSExchange.twist
  rw [←raw_generator P,multiple,multiple,multiple,multiple,addition,←mul_nsmul,←add_nsmul]
  apply congrArg (raw P)
  rw [Nat.mul_comm t.val b.val,residue P (a.val+b.val*t.val)]
  congr 1
  simp [ZMod.val_add,ZMod.val_mul,Nat.add_mod_mod]
end Foundations.PairingTwistLinear
