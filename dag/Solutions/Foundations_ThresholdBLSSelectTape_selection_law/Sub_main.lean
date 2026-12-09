import Definitions.Def_Foundations_ThresholdBLSSelectTape

open Foundations
open Foundations.ThresholdBLSSelectTape
open SigabaNeo SigabaNeo.Tape.Prog Turing Cslib RSAHashWires RSAHashStages ShamirRoot MerkleBounds
open ThresholdBLSSource

theorem solution (A : Adversary) (cap : Limits) (input pk : W) :
    ((machine A.select input pk.length).M.run pk).map
      (fun raw => parse cap (CSM.peel raw).1) = start A cap input := by
  apply Foundations.ThresholdBLSSelectTape.source <;> assumption
