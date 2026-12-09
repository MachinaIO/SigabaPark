import Definitions.Def_Foundations_FiatShamirROMComputational

open Foundations SigabaNeo Cslib
open scoped ENNReal

theorem solution (R : SigmaProtocol.Relation) (p : SigmaProtocol.Params)
    (I : Impl SigmaProtocol.sig) (x : R.X) (y : R.Y) (hxy : R.rel x y)
    (s : ROM.State) (label : ROM.Word) (sim : Bool) :
    ((SigmaProtocol.chvzkOracle R p I sim (0,encodeTuple [R.encX x,R.encY y]) false).map
      (FiatShamirROMComputational.post label s)) =
    if sim then FiatShamirROMProgramming.simulated p I y s label
    else FiatShamirROMProgramming.programmed p I x y s label := by
  exact FiatShamirROMComputational.embedded R p I x y hxy s label sim
