import Definitions.Def_Foundations_BonehBoyen

open Foundations Foundations.BonehBoyen

theorem Foundations.BonehBoyen.signature_equations {F : Type} [Field F] [DecidableEq F] (a b h m r : F)
    (hadm : a+r*b+m ≠ 0) :
    (sgSign a b m r).2 * (a-m) + (sgSign a b m r).1 = b ∧
    bbSign a b h m r * (a+r*b+m) = h := by sorry
