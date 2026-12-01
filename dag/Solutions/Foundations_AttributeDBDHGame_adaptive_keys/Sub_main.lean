import Definitions.Def_Foundations_AttributeDBDHGame

open Foundations Foundations.AttributeDBDHGame
open Cslib Pairing PairingFunctionalEvaluation AttributePairingFE AttributePairingCipher AttributeDBDHKeys AttributeDBDHView
variable (P : Certified.Params) {I : Type}

theorem solution (S : I → Bool) (r : I → F P) (hr : ∀ i,r i≠0) (a b c : F P) (ha : a≠0)
    (adv : Adversary (I:=I) P) (bit : Bool) :
    simulation P S r (source P a) (source P b) (twist P a) (twist P c) (target P (a*b*c)) adv bit =
      experiment P S (publicKey P (exponent P S r a) (a*c)) (fun p => honest P (exponent P S r a) p (a*c))
        (fun m => encrypt P (publicKey P (exponent P S r a) (a*c)) S b (target P m)) adv bit := by
  apply AttributeDBDHGame.real_game <;> assumption
