import Definitions.Def_Foundations_PolynomialDBDHGame

open Foundations Foundations.PolynomialDBDHGame
open Cslib Pairing PairingFunctionalEvaluation PolynomialDBDHCipher AttributeDBDHKeys AttributeDBDHWire
variable (P : Certified.Params) {I : Type} [Fintype I]
local instance : Fact P.val.q.Prime := ⟨(Params.primes_of_check P.property.1).2⟩

theorem solution (x y : V (I:=I) P) (A : Client (I:=I) P) :
    (dbdhIdeal P.val).bind (reader P x y x A)=(dbdhIdeal P.val).bind (reader P x y y A) := by
  apply PolynomialDBDHGame.ideal_word_law <;> assumption
