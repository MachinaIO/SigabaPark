import Definitions.Def_Foundations_BonehBoyen

open Foundations Foundations.BonehBoyen

theorem Foundations.BonehBoyen.sg_extract {F : Type} [Field F] (cs : List F) (a m r w h : F)
    (d : ℕ) (hr : evalPoly m cs ≠ r)
    (hv : w * (a-m) + r = evalPoly a cs) :
    let inv := (w - quotientEval a m cs) / (evalPoly m cs - r)
    inv * (h*a^(d+2) - h*m^(d+2)) - h*powerTail a m d = h*a^(d+1) := by sorry
