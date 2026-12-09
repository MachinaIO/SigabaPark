import Definitions.Def_Foundations_BLSExchange
/-! # Contract-bound resolution of an optimistic BLS exchange
The contract fixes both addressees, their verification keys, and the common
message hash. A caller has no control over either delivery address. -/
namespace Foundations.BLSExchangeResolution
open Pairing BLSArithmetic BLSExchange BLSAggregateWire
variable (P : Certified.Params) {Addr : Type}
structure Contract (P : Certified.Params) (Addr : Type) where
  alice : Addr
  bob : Addr
  keyA : BLSExchange.F P
  keyB : BLSExchange.F P
  hash : BLSExchange.F P
def verifies (key hash : BLSExchange.F P) (word : W) :=
  Accepts P ⟨key.val,ZMod.val_lt _⟩ ⟨hash.val,ZMod.val_lt _⟩ word
theorem verified (key hash : BLSExchange.F P) (word : W) :
    verifies P key hash word ↔ word=group P (hash*key) := by
  rw [verifies,BLSAggregateROM.honest_signature]
  simp [group,ZMod.val_mul]
noncomputable def resolve (c : Contract P Addr) (t : BLSExchange.F P) (v w sb : W) := by
  classical
  exact (BLSExchange.decrypt P t v w).map fun sa =>
    dispatch c.alice c.bob (decide (verifies P c.keyB c.hash sb)) (decide (verifies P c.keyA c.hash sa)) sa sb
theorem resolution (c : Contract P Addr) (t : BLSExchange.F P) (v w sb : W)
    (accepted : test P t c.hash c.keyA v w) (bob : verifies P c.keyB c.hash sb) :
    resolve P c t v w sb=PMF.pure (some ((c.alice,group P (c.hash*c.keyB)),(c.bob,group P (c.hash*c.keyA)))) := by
  classical
  have ha := (verified P c.keyA c.hash _).mpr rfl
  rw [resolve,recover P _ _ _ _ _ accepted,PMF.pure_map]
  simp only [dispatch,decide_eq_true bob,decide_eq_true ha,Bool.and_self,ite_true]
  rw [(verified P ..).mp bob]
end Foundations.BLSExchangeResolution
