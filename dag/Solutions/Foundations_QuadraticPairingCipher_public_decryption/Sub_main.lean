import Definitions.Def_Foundations_QuadraticPairingCipher

open Foundations Foundations.QuadraticPairingCipher
open Pairing PairingFunctionalEvaluation QuadraticPairingFE BLSArithmetic
variable (P : Certified.Params) {I : Type}
local instance : Fact P.val.q.Prime := ⟨(Params.primes_of_check P.property.1).2⟩

theorem solution (tw : TwistLaw P) (s t : I → F P) (w : Basis (F P)) (hw : det P w≠0)
    (g : F P) (x y : I → F P) (rows : List (I × I)) (f : I × I → F P)
    (values : List (F P)) (h : form P rows f x y ∈ values) :
    decode P values (decrypt P (encrypt P (publicKey P s t) w g x y) rows f (functionalKey P rows f s t)) =
      some (form P rows f x y) := by
  apply QuadraticPairingCipher.decoded <;> assumption
