import Definitions.Def_Foundations_BLSExchangeResolution
import Definitions.Def_Foundations_BLSExchangePrivacy
/-! # Public verification of an optimistic exchange escrow
The verifier takes subgroup points with checked membership and uses only
public points. Its equation uses three pairing evaluations and one target
multiplication. -/
namespace Foundations.BLSExchangePublic
open Pairing PairingFunctionalEvaluation BLSExchangeResolution
variable (P : Certified.Params)
abbrev K := ZMod P.val.q
def InSource (x : BasePoint) := ∃ r : K P,x=source P r
def verifier (tracy alice : TwistPoint) (h v w : BasePoint) :=
  P.val.pair w P.val.gen2 == P.val.mul (P.val.pair v tracy) (P.val.pair h alice)
theorem verification_iff (t a h i j : K P) :
    verifier P (twist P t) (twist P a) (source P h) (source P i) (source P j)=true ↔ j=i*t+h*a := by
  simp only [verifier,beq_iff_eq,source,BLSExchange.leftPower,twist,BLSExchange.pairPower,
    BLSAggregateROM.product_power,Target.powers_eq_iff _ P.property.1]
  constructor
  · intro eq
    have e := (ZMod.natCast_eq_natCast_iff' _ _ P.val.q).mpr eq
    simpa using e
  · intro eq
    apply (ZMod.natCast_eq_natCast_iff' _ _ P.val.q).mp
    simpa using eq
theorem accepted (t a h : K P) (v w : BasePoint) (hv : InSource P v) (hw : InSource P w)
    (ok : verifier P (twist P t) (twist P a) (source P h) v w=true) :
    BLSExchange.decrypt P t (P.val.curve.encPoint v) (P.val.curve.encPoint w) =
      PMF.pure (BLSAggregateWire.group P (h*a)) := by
  obtain ⟨i,rfl⟩ := hv
  obtain ⟨j,rfl⟩ := hw
  have eq := (verification_iff P t a h i j).mp ok
  apply BLSExchange.recover
  apply (BLSExchange.check P ..).mpr
  exact ⟨i,rfl,eq ▸ rfl⟩
end Foundations.BLSExchangePublic
