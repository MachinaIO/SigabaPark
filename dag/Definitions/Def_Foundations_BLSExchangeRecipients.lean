import Definitions.Def_Foundations_BLSExchangeResolution
/-! # Caller-selected recipients in Protocol 15.1
A valid signature by Carol can be substituted when the resolution request
selects the second signer. Binding Bob's key and address to the contract
removes this delivery trace. -/
namespace Foundations.BLSExchangeRecipients
open Pairing BLSExchange BLSExchangeResolution BLSAggregateWire
variable (P : Certified.Params) {Addr : Type}
noncomputable def unbound (alice caller : Addr) (aliceKey callerKey hash : BLSExchange.F P) (sa sc : W) := by
  classical
  exact dispatch alice caller (decide (verifies P callerKey hash sc)) (decide (verifies P aliceKey hash sa)) sa sc
theorem substituted (alice bob carol : Addr) (ne : carol≠bob) (a c h : BLSExchange.F P) :
    unbound P alice carol a c h (group P (h*a)) (group P (h*c)) =
      some ((alice,group P (h*c)),(carol,group P (h*a))) ∧
    ∀ sa sb,unbound P alice carol a c h (group P (h*a)) (group P (h*c)) ≠ some ((alice,sb),(bob,sa)) := by
  classical
  have ha := (verified P a h _).mpr rfl
  have hc := (verified P c h _).mpr rfl
  simp [unbound,dispatch,ha,hc,ne]
end Foundations.BLSExchangeRecipients
