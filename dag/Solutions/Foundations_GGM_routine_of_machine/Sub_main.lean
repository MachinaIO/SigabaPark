import Definitions.Def_Foundations_Impl_GGM_RoutineMach

open SigabaNeo Foundations

theorem solution : ∃ c d : ℕ, GGM.RoutineSpec c d :=
  ⟨_, _, Foundations.GGMRoutine.routine_of_machine_main⟩
