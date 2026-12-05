import Definitions.Def_Foundations_ParallelOffsetTape

open Foundations
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo ModArith
open Foundations.ParallelOffsetTape

theorem Foundations.ParallelOffsetTape.core_resources (L : ℕ) : program.timeBound L ≤ 757*(L+1)^3+349*(L+1)^2 ∧ program.size=12445 := by
  sorry
