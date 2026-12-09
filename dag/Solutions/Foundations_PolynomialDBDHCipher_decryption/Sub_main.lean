import Definitions.Def_Foundations_PolynomialDBDHCipher

open Foundations Foundations.PolynomialDBDHCipher
open Cslib Pairing PairingFunctionalEvaluation
variable (P : Certified.Params) {I : Type} [Fintype I]

theorem solution (rows : List I) (perm : rows.Perm (Finset.univ : Finset I).val.toList)
    (s x f : Vec (I:=I) P) (b : F P) :
    out P (enc P (master P s) x b) f (dot P f s) rows = target P (dot P f x) := by
  apply PolynomialDBDHCipher.decrypts <;> assumption
