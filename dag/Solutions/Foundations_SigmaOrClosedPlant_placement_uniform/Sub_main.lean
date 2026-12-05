import Definitions.Def_Foundations_SigmaOrClosedPlant

open SigabaNeo Foundations Foundations.SigmaOrClosedPlant

theorem solution :
    ∃ C d : ℕ, ∀ (i : Input) (right : Bool),
      (start right i.header i.u i.v i.G i.B).M.cost ≤ C*(size i+1)^d ∧
      ∀ (y : List Bool), y.length=i.u → ∀ (keys : PMF (List Bool × List Bool)),
        i.G.run (encodeTuple [i.header])=keys.map SigmaORView.report →
        (∀ k∈keys.support,k.1.length=i.u ∧ k.2.length=i.v) →
        (start right i.header i.u i.v i.G i.B).M.run (encodeTuple [y])=
          keys.bind fun k => i.B.run (formatted right k.2 y k.1) := by
  obtain ⟨C,d,h⟩ := uniform
  exact ⟨C,d,fun i r => ⟨h i r,fun y hy keys hg hw => law r _ _ _ _ _ y hy keys hg hw⟩⟩
