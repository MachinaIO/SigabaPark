import Definitions.Def_Foundations_RandomMapOrbit

open Foundations

open Foundations.RandomMapOrbit

theorem solution {X : Type} [Fintype X] [DecidableEq X] [Nonempty X] (m : ℕ) (threshold : 2*Fintype.card X≤(m+1)*m) :
    2*Nat.card (Good X m) ≤ Nat.card (X × (X → X)) := by
  classical
  exact RandomMapOrbit.half m threshold
