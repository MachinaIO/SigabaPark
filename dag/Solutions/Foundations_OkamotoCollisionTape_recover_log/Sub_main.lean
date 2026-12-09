import Definitions.Def_Foundations_OkamotoCollisionTape

open SigabaNeo Cslib Turing MultiTapeMachine Foundations
open Foundations.OkamotoCollisionTape Foundations.LogFieldShift

/-- Recover log for the compiled machine. -/
theorem solution (P : ZP) [Fact P.q.Prime] (v : P.Valid) (a b c d h y : ZMod P.q)
    (first : a+b*h=y) (second : c+d*h=y) (diff : b≠d) :
    (solve P v).M.run (encodeTuple [sc P a,sc P b,sc P c,sc P d])=PMF.pure (encodeTuple [sc P h]) := by
  exact Foundations.OkamotoCollisionTape.recover P v a b c d h y first second diff
