import Definitions.Def_Foundations_CramerShoup_MBase

open SigabaNeo Foundations

theorem Foundations.CramerShoup.keyGen_exists :
    ∃ K : ℕ, ∀ (C : CramerShoup.Comp) (t : ℕ), C.P.Valid →
      ∃ (M : Machine) (st : CramerShoup.Rest → List Bool),
        (∀ x, M.run x = (NumberKit.expSampler C.P.q t).bind fun a =>
          (CramerShoup.restLaw C (NumberKit.expSampler C.P.q t)).map fun r =>
            encodeTuple [CramerShoup.pkWord C a r, st r]) ∧
        M.cost ≤ K * CSM.X C t ^ 52 := by sorry
