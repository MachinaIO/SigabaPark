import Definitions.Def_Foundations_AttributeDBDHReduction

open Foundations Foundations.AttributeDBDHReduction
open Cslib Pairing PairingFunctionalEvaluation AttributePairingFE AttributePairingCipher AttributeDBDHKeys
open AttributeDBDHView AttributeDBDHGame AttributeDBDHWire
variable (P : Certified.Params) {I : Type} [Fintype I] [DecidableEq I]
local instance : Fact P.val.q.Prime := ⟨(Params.primes_of_check P.property.1).2⟩

theorem solution (S : I → Bool) (adv : Adversary (I:=I) P) (bit : Bool) :
    ((bdhSample P.val).map (fun (w,z) => w++z)).bind (reader P S adv bit)=actual P S adv bit := by
  apply AttributeDBDHReduction.real_law <;> assumption
