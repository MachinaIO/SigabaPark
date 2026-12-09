import Definitions.Def_Foundations_PolynomialDBDHGame

open Foundations Foundations.PolynomialDBDHGame
open Cslib Pairing PairingFunctionalEvaluation PolynomialDBDHCipher AttributeDBDHKeys AttributeDBDHWire
variable (P : Certified.Params) {I : Type} [Fintype I]
local instance : Fact P.val.q.Prime := ⟨(Params.primes_of_check P.property.1).2⟩

theorem solution (x y m : V (I:=I) P) (A : Client (I:=I) P) :
    ((bdhSample P.val).map (fun (w,z) => w++z)).bind (reader P x y m A)=
    (uniform P).bind (game P x y m A) := by
  apply PolynomialDBDHGame.real_word_law <;> assumption
