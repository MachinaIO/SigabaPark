import Definitions.Def_Foundations_IDPrivateClose

open Foundations
open SigabaNeo Cslib IDHostCircuit IDPrivateProjection
open Foundations.IDPrivateClose

/-- The ordinary verifier checks the canonical zero handle. A malformed finish preserves a live private register, while every successful lookup retires it. -/
theorem solution (p : ID.Params) (I : Impl ID.sig) (vk q : W) (s : ID.GameState)
    (length : s.verifiers.length≤1) (bad : q≠encodeTuple [[],nth 1 q]) :
    (IDRepeatedHost.single p I vk [] 5 q s).map report = PMF.pure ([],register s) := by
  exact Foundations.IDPrivateClose.invalid p I vk q s length bad
