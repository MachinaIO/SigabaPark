import Definitions.Def_Foundations_OneAssociatedCCA

open Foundations
open Cslib SigabaNeo OneAssociatedGame OneAssociatedUnion RejectionGuess OneAssociatedSemantic
open Foundations.OneAssociatedCCA

theorem solution (p : Params) (E : Impl Cipher.sig) (M : Impl MAC.sig) (h : Admitted p E M) (A : Machine 2) :
    let a := A.machine.runOracle A.time (publicWord p)
    (∀ km, (route p M km a []).IsQueryBounded 1) ∧
    (∀ ke b j, (OneAssociatedStop.select p E ke b a [] j).IsQueryBounded 1) ∧
    |outputsOne (real p E M true A) - outputsOne (real p E M false A)| ≤
      |outputsOne (privacy p E M true A) - outputsOne (privacy p E M false A)| +
      (∑ j ∈ Finset.range A.time, risk p E M true A j) +
      (∑ j ∈ Finset.range A.time, risk p E M false A j) := by
  exact OneAssociatedCCA.advantage p E M h A
