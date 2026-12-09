import Definitions.Def_Foundations_OneAssociatedAdmission

open Foundations
open SigabaNeo Tape Tape.Prog Cslib Turing MRoutine RejectionAdmission OneAssociatedGame
open Foundations.OneAssociatedAdmission

theorem Foundations.OneAssociatedAdmission.bounded_run (p : Params) (q : Word) (cs : List Word) :
    (program p).run (Inline.layout (m:=3) q [] (encodeTuple cs)) =
      Inline.layout q (if (OneAssociatedSemantic.parse p q cs).isSome then [true] else []) (encodeTuple cs) := by
  sorry
