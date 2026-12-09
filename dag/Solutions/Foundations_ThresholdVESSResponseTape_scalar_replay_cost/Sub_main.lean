import Definitions.Def_Foundations_ThresholdVESSResponseTape

open Foundations Foundations.ThresholdVESSResponseTape
open SigabaNeo SigabaNeo.Lattices.Algo Cslib PrimeShamirWords PrimeShamirTape
variable {q K : ℕ} [NeZero q]

theorem solution (b : ℕ) (fs : List (Form q K)) :
    (calculate b fs).cost≤1000000000000000000*(b+b*K+work b (b+b*K) fs.length 0+10)^3 :=
  Foundations.ThresholdVESSResponseTape.cost b fs
