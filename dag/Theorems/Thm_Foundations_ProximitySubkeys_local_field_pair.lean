import Definitions.Def_Foundations_ProximitySubkeys

open Foundations SigabaNeo Cslib Foundations.ProximityAffineTape SigabaNeo.Lattices.Algo

theorem Foundations.ProximitySubkeys.local_field_pair (P h t : ℕ) (x : Fin t → List Bool) (len : ∀ i, (x i).length=2*h)
    (i : Fin t) :
    let m := LinearSigma.unpack P h (2*t) (List.ofFn x).flatten
    (m (left i),m (right i)) =
      ((val ((x i).take h) : ZMod P), (val ((x i).drop h) : ZMod P)) := by
  sorry
