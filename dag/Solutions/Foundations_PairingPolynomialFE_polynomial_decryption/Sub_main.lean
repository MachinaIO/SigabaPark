import Definitions.Def_Foundations_PairingPolynomialFE

open Foundations Foundations.PairingPolynomialFE
open Pairing PairingFunctionalEvaluation QuadraticPairingFE QuadraticPairingCipher
variable (P : Certified.Params) {I : Type}

theorem solution (tw : TwistLaw P) (s t : Option I → F P)
    (w : Basis (F P)) (hw : det P w≠0) (g : F P) (x : I → F P)
    (f : Polynomial I (F P)) (values : List (F P)) (mem : evaluate P f x ∈ values) :
    decode P values (QuadraticPairingFE.decrypt P
      (encrypt P (publicKey P s t) w g (augment P x) (augment P x)) (rows P f) (coeff P f)
      (functionalKey P (rows P f) (coeff P f) s t))=some (evaluate P f x) := by
  apply PairingPolynomialFE.polynomial <;> assumption
