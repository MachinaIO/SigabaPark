import Definitions.Def_Foundations_Impl_Yao_AuthHyb

open SigabaNeo Foundations

/-- A single polynomial bounds every authenticity reduction, including its
description. The coefficient and degree are independent of all security levels. -/
theorem Foundations.Yao.authReduction_exists_uniform :
    ∃ C e : ℕ, 1 ≤ e ∧ ∀ (p : Garbling.Params) (k κ ι : ℕ)
      (g : Impl PRF.sig) (F : List Bool → List Bool → List Bool),
      Yao.PRFComputes (Yao.prfParams k κ ι) g F →
      ∀ (A : Machine 1) (j : Fin (Yao.nW p)), ∃ B : Machine 1,
        Yao.AuthReductionLaw p ι κ F k A B j ∧
        B.cost ≤ C * (p.secBits + p.inputs + p.gates + p.outputs + k + κ + ι + 1)^e *
          (PRF.cost g)^e * A.cost^e := by
  sorry
