import Definitions.Def_Foundations_CBCOracleTagReduction

open Foundations
open SigabaNeo SigabaNeo.Tape Cslib Turing MRoutine
open ElGamalM EtMM EtMR CTRR
open CBCOracleTagTape (W)
open CBCOracleTagPhases (clock phases prog)
open CBCOracleTagLaw (answer)
open Foundations.CBCOracleTagReduction

theorem solution (n L : ℕ) (x : W) (A : Machine 1) :
    (reduction n L x A).cost ≤ factor n L x*A.cost := by
  exact Foundations.CBCOracleTagReduction.cost n L x A
