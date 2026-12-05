import Definitions.Def_Foundations_AttributePairingCipher

open Foundations Foundations.AttributePairingCipher
open Pairing PairingFunctionalEvaluation AttributePairingFE BLSArithmetic
variable (P : Certified.Params) {A : Type}

theorem Foundations.AttributePairingCipher.attribute_decryption (t : A → F P) (ht : ∀ a,t a≠0) (coins : List Bool → F P)
    (y s m : F P) (present : A → Bool) (p : Policy A) :
    decrypt P (derive P t coins p [] y) (encrypt P (publicKey P t y) present s (target P m)) =
      if allows present p then some (target P m) else none := by
  sorry
