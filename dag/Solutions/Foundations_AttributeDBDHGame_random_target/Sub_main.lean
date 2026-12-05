import Definitions.Def_Foundations_AttributeDBDHGame

open Foundations Foundations.AttributeDBDHGame
open Cslib Pairing PairingFunctionalEvaluation AttributePairingFE AttributePairingCipher AttributeDBDHKeys AttributeDBDHView
variable (P : Certified.Params) {I : Type}

theorem solution (S : I → Bool) (r : I → F P) (A B : BasePoint) (A₂ C : TwistPoint)
    (adv : Adversary (I:=I) P) :
    (uniform P).bind (fun z => simulation P S r A B A₂ C (target P z) adv false) =
    (uniform P).bind (fun z => simulation P S r A B A₂ C (target P z) adv true) := by
  apply AttributeDBDHGame.ideal_game <;> assumption
