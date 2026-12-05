import Definitions.Def_Foundations_GQChecked

open SigabaNeo Foundations Cslib SigabaNeo.Lattices.Algo
open Foundations.GQChecked
open Classical

/-- Total GQ verification on arbitrary strings, checking all field lengths, three unit memberships, the challenge range and the verification equation. -/
theorem solution (W n e : ℕ) [NeZero n] (hn : 1<n) (hw : n<2^W) (he : e<2^W) (x : Wd) :
    (validator W n e).run x = PMF.pure (encodeTuple [[decide (stated W n e x)]]) := by
  exact Foundations.GQChecked.run_validator W n e hn hw he x
