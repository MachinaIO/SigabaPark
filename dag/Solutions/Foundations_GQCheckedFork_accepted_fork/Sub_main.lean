import Definitions.Def_Foundations_GQCheckedFork

open SigabaNeo Foundations Cslib SigabaNeo.Lattices.Algo
open Foundations.GQCheckedFork
open Foundations.GQTape Foundations.GQChecked

/-- Compiled extraction from two arbitrary packets accepted by the checked GQ machine with shared key and commitment and distinct challenges. -/
theorem solution (W n e : ℕ) [NeZero n] (hn : 1<n) (hw : n<2^W) (he : e<2^W) (hp : e.Prime)
    (x y : Wd) (okx : (validator W n e).run x=PMF.pure (encodeTuple [[true]]))
    (oky : (validator W n e).run y=PMF.pure (encodeTuple [[true]]))
    (key : value x 0=value y 0) (commitment : value x 1=value y 1) (diff : value x 2≠value y 2) :
    ∃ u : U n, ((u:ZMod n)^e)=(value x 0 : ZMod n) ∧
      (recover W n e).M.run (x++y)=PMF.pure (word W u) := by
  exact Foundations.GQCheckedFork.fork W n e hn hw he hp x y okx oky key commitment diff
