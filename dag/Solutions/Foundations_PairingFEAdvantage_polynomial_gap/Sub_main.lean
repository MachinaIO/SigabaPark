import Definitions.Def_Foundations_PairingFEAdvantage

open Foundations Foundations.PairingFEAdvantage
open Cslib Pairing PairingFunctionalEvaluation AttributeDBDHKeys
variable (P : Certified.Params)
open PolynomialDBDHCipher PolynomialDBDHGame

theorem solution {J I : Type} [Fintype I] (monomials : I → List J) (x y : J → F P)
    (A : Client (I:=I) P) :
    ∃ b : Bool,|((polyGame P monomials x y A false) true).toReal-((polyGame P monomials x y A true) true).toReal| ≤
      2*gap P (reader P (features P monomials x) (features P monomials y) (features P monomials (if b then y else x)) A) := by
  apply PairingFEAdvantage.polynomial <;> assumption
