import Definitions.Def_Foundations_BonehBoyen

open Foundations Foundations.BonehBoyen

theorem Foundations.BonehBoyen.public_power_evaluation {F G : Type} [Field F] [AddCommGroup G] [Module F G] (m a : F) (g : G) (cs : List F) :
    (divideAt m cs).1 = evalPoly m cs ∧
    (divideAt m cs).2.length = cs.length-1 ∧
    combine (divideAt m cs).2 ((List.range (cs.length-1)).map (fun i => a^i • g)) =
      quotientEval a m cs • g := by sorry
