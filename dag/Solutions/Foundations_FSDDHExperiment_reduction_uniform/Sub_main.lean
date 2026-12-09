import Definitions.Def_Foundations_FSDDHExperiment

open Foundations
open Cslib SigabaNeo ROM DLog SigabaNeo.Lattices.Algo NumberKit RSAHashStages RSAHashWires ShamirRoot GQTape FSDDHMachine
open Foundations.FSDDHExperiment

theorem solution (P : ZpParams) (z : ℕ) (M D : Machine) (messages : Messages P) (hv : P.Valid) (ready : Ready P M messages) (fits : Fits P z messages) :
    decision P z M D false P.desc.ddhIdeal=decision P z M D true P.desc.ddhIdeal := by
  apply FSDDHExperiment.erased <;> assumption
