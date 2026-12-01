import Definitions.Def_Foundations_ThresholdSpanMatrixPass

open Foundations Foundations.ThresholdSpanMatrixPass
open SigabaNeo SigabaNeo.Lattices.Algo Cslib CurveField RSAHashWires RSAHashStages ShamirRoot
open ThresholdSpanPivotTape (arg cell)
open PrimeShamirTapeSchemes (pack)
variable {q m n : ℕ} [Fact q.Prime]

theorem solution (p : Fin n → ZMod q) (a : Fin m → Fin n → ZMod q) (j : Fin n) (hp : p j≠0) :
    (machine q m j).run (encodeTuple [pack (W q) p,packed (W q) a])=
      PMF.pure (encodeTuple (List.ofFn (fun z => word q (update p a j z).val))) :=
  Foundations.ThresholdSpanMatrixPass.run p a j hp
