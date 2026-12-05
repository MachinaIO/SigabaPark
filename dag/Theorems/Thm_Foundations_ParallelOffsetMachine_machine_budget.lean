import Definitions.Def_Foundations_ParallelOffsetMachine

open Foundations
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo ModArith Cslib Turing
open Foundations.ParallelOffsetMachine

theorem Foundations.ParallelOffsetMachine.machine_budget (w p k : ℕ) : (machine w p k).cost ≤ budget w := by
  sorry
