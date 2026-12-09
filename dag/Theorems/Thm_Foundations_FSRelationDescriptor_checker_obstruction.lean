import Definitions.Def_Foundations_FSRelationDescriptor

open Foundations
open SigabaNeo Cslib ROM SigmaProtocol FiatShamirROMProgramming
open Foundations.FSRelationDescriptor

theorem Foundations.FSRelationDescriptor.checker_obstruction  : ¬∃ check : Word → Word → PMF Bool, ∀ (R : Relation) (w : Word),
    check R.desc w=PMF.pure (request R w).isSome := by
  sorry
