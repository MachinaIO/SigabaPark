import Definitions.Def_Foundations_GaloisReservedFetch

open Foundations
open SigabaNeo Cslib Turing Tape Tape.Prog
open GaloisRuntimeStream (W)
open Foundations.GaloisReservedFetch

theorem solution (B L : ℕ) (A : Machine 1) : (machine B L A).cost≤overhead B L A*A.cost := by
  exact GaloisReservedFetch.cost B L A
