import Definitions.Def_Foundations_RandomMapOrbit

open Foundations

open Foundations.RandomMapOrbit

theorem solution {X : Type} [Fintype X] [DecidableEq X] (m : ℕ) :
    Nat.card (Good X m)*(Fintype.card X)^m =
      (Fintype.card X).descFactorial (m+1)*(Fintype.card X)^(Fintype.card X) := by
  classical
  exact RandomMapOrbit.cardinality m
