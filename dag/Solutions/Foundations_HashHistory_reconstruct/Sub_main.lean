import Definitions.Def_Foundations_HashHistory

open Foundations SigabaNeo

theorem solution (M : Machine) (H : List Bool → List Bool) (w q : ℕ)
    (hlen : ∀ x : List Bool, x.length=w → (H x).length=w)
    (hlaw : ∀ x : List Bool, x.length=w → M.run x=PMF.pure (H x)) :
    (HashHistory.machine M w q).cost ≤ HashHistory.overhead w q*M.cost^6 ∧
      ∀ y : List Bool, y.length=w → (HashHistory.machine M w q).run y =
        PMF.pure (encodeTuple (IteratePassword.history H q y)) := by
  exact ⟨HashHistory.cost ..,HashHistory.run_machine M H w q hlen hlaw⟩
