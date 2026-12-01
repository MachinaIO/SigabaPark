import Definitions.Def_Foundations_RandomMapDetector

open Foundations
open Function
open Foundations.RandomMapDetector

theorem solution  {X : Type} [Fintype X] [DecidableEq X] [Nonempty X] (m : ℕ)
    (threshold : 2*Fintype.card X≤(m+1)*m) :
    (∀ (p : X × (X → X)),(run p.2 p.1 m).calls=3*m) ∧
    2*Nat.card {p : X × (X → X) // (run p.2 p.1 m).met=false} ≤ Nat.card (X × (X → X)) := by
  classical
  exact RandomMapDetector.half m threshold
