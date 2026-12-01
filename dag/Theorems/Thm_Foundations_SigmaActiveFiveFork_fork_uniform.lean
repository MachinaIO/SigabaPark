import Definitions.Def_Foundations_SigmaActiveFiveFork

open Foundations Foundations.SigmaActiveFiveFork
open SigabaNeo Cslib SigmaActiveFive MerkleBounds

theorem Foundations.SigmaActiveFiveFork.fork_uniform :
∃ K d : ℕ,∀ i : Args,(inverter i.p i.v i.N i.L i.h i.w i.A i.E).cost≤K*(size i+1)^d := by
  sorry
