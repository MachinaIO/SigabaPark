import Definitions.Def_Foundations_IntersectionTagView

open Foundations.IntersectionTagView Cslib

theorem solution {u v n m : ℕ} (overlap : Finset (Fin u))
    (ids : Fin u ⊕ Fin v → BitString n) (hids : Function.Injective ids) :
    ideal m overlap ids = simulation v m overlap := by
  unfold ideal simulation
  rw [← Probability.PMF.uniformOfFintype_map_comp (R := BitString m) hids, PMF.map_comp]
  rfl
