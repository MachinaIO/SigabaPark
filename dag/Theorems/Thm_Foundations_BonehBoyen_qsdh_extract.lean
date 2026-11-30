import Definitions.Def_Foundations_BonehBoyen

open Foundations Foundations.BonehBoyen

theorem Foundations.BonehBoyen.qsdh_extract {F : Type} [Field F] (cs : List F) (a c w : F)
    (hv : w * (a+c) = evalPoly a cs) (hf : evalPoly (-c) cs ≠ 0) :
    a+c ≠ 0 ∧ (w - quotientEval a (-c) cs) / evalPoly (-c) cs = (a+c)⁻¹ := by sorry
