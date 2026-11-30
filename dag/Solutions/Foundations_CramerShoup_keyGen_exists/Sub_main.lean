import Definitions.Def_Foundations_CramerShoup_KeyGen

open SigabaNeo Foundations

theorem solution :
    ∃ K : ℕ, ∀ (C : CramerShoup.Comp) (t : ℕ), C.P.Valid →
      ∃ (M : Machine) (st : CramerShoup.Rest → List Bool),
        (∀ x, M.run x = (NumberKit.expSampler C.P.q t).bind fun a =>
          (CramerShoup.restLaw C (NumberKit.expSampler C.P.q t)).map fun r =>
            encodeTuple [CramerShoup.pkWord C a r, st r]) ∧
        M.cost ≤ K * CSM.X C t ^ 52 := by
  refine ⟨500000^12 * CSM.KMX^13, fun C t hv => ?_⟩
  exact ⟨CSM.keyGenM C t, CSM.st C, CSM.run_keyGenM C hv t, CSM.cost_keyGenM C t⟩
