import Definitions.Def_Foundations_OneAssociatedAdmission

open Foundations
open SigabaNeo Tape Tape.Prog Cslib Turing MRoutine RejectionAdmission OneAssociatedGame
open Foundations.OneAssociatedAdmission

theorem solution (p : Params) : (program p).LoopFree ∧ (program p).CoinFree ∧ (program p).pcount≤count (casesFor p) := by
  exact OneAssociatedAdmission.resources p
