import Definitions.Def_Foundations_CBCVariableReduction

open Foundations
open SigabaNeo SigabaNeo.Tape Cslib Turing MRoutine
open ElGamalM EtMM EtMR CTRR
open CBCOracleTagTape (W)
open CBCVariablePhases (clock phases prog)
open CBCVariableLaw (answer)
open Foundations.CBCVariableReduction

theorem solution (n L : ℕ) (x : W) (A : Machine 1) :
    (reduction n L x A).cost ≤ factor n L x*A.cost := by
  exact Foundations.CBCVariableReduction.cost n L x A
