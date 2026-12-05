import Definitions.Def_Foundations_OrbitLocalChoices

open Foundations

open Foundations.OrbitLocalChoices

theorem solution {X : Type} [Fintype X] [DecidableEq X] (t : ℕ) (moves : Fin t → X → X) :
    let a := fun x => Finset.univ.image (fun i => moves i x)
    Nat.card (Allowed a) ≤ t^(Fintype.card X) ∧
    Fintype.card X^Fintype.card X-t^Fintype.card X ≤
      Nat.card {f : X → X // ∃ x, f x ∉ a x} := by
  classical
  exact OrbitLocalChoices.transition_gap t moves
