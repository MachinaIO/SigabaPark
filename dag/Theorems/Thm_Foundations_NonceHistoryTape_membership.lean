import Definitions.Def_Foundations_NonceHistoryTape

open Foundations SigabaNeo Cslib Foundations.NonceHistoryTape

theorem Foundations.NonceHistoryTape.membership (v T : ℕ) :
    (machine v T).cost ≤ budget v T ∧ ∀ (x : List Bool) (xs : List (List Bool)),
    x.length=v → xs.length≤T → (∀ y∈xs, y.length=v) →
    (machine v T).run (encodeTuple [x,encodeTuple xs]) = PMF.pure [decide (x ∈ xs)] := by
  sorry
