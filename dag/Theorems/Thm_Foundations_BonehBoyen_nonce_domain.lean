import Definitions.Def_Foundations_BonehBoyen

open Foundations Foundations.BonehBoyen

theorem Foundations.BonehBoyen.nonce_domain {F : Type} [Field F] (a b m : F) (hb : b ≠ 0) :
    Function.Bijective (fun r : F => a+r*b+m) ∧
    (∀ d : F, a+((d-a-m)/b)*b+m = d) ∧
    (∀ r : F, a+r*0+(-a) = 0) := by sorry
