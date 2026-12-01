import Definitions.Def_Foundations_AKEHSMPrequery

open Foundations
open SigabaNeo Cslib AKEPartner AKEWireCheck
open AKEHSMPrequery

theorem solution (four second : Bool) (pk c peer : W) :
    predicted four (signWord four second pk c peer)=some c := by
  exact AKEHSMPrequery.bound_word four second pk c peer
