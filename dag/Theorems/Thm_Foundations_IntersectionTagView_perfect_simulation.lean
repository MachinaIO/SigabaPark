import Definitions.Def_Foundations_IntersectionTagView

open Foundations.IntersectionTagView Cslib

theorem Foundations.IntersectionTagView.perfect_simulation {u v n m : ℕ} (overlap : Finset (Fin u))
    (ids : Fin u ⊕ Fin v → BitString n) (hids : Function.Injective ids) :
    ideal m overlap ids = simulation v m overlap := by
  sorry
