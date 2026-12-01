import Definitions.Def_Foundations_ThresholdSpanPackedAffine

open Foundations Foundations.ThresholdSpanPackedAffine
open SigabaNeo SigabaNeo.Lattices.Algo Cslib RSAHashStages RSAHashWires ShamirRoot
open PrimeShamirTapeSchemes (pack)
open ThresholdSpanMatrixPass (get)
variable {q n : ℕ} [Fact q.Prime]

theorem solution (b : ℕ) (hb : 2*q≤2^b) (a y c : Fin n → ZMod q) :
    (machine q b n).run (encodeTuple [pack b a,pack b y,pack b c])=PMF.pure (pack b (fun i => y i+a i*c i)) :=
  Foundations.ThresholdSpanPackedAffine.run b hb a y c
