import Definitions.Def_Foundations_ThresholdSpanRestoreTape

open Foundations Foundations.ThresholdSpanRestoreTape
open SigabaNeo SigabaNeo.Lattices.Algo Cslib RSAHashStages RSAHashWires ShamirRoot CurveField
open ThresholdSpanReverseStack ThresholdSpanEliminate
open PrimeShamirTapeSchemes (pack)
open ThresholdSpanPackedAffine (catAll cat_eval)
open ThresholdSpanMatrixPass (get)
variable {n q : ℕ} [Fact q.Prime]

theorem solution (r : Row (ZMod q) n) (x : Fin n → ZMod q) (j : Fin n) (hn : r.1 j≠0) :
    (machine q j).M.run (encodeTuple [pack (W q) r.1,pack (W q) x,word q r.2.val])=
      PMF.pure (pack (W q) (restore x (r,j))) :=
  Foundations.ThresholdSpanRestoreTape.run r x j hn
