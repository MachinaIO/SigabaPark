import Definitions.Def_Foundations_Yao_LawsC

open SigabaNeo Foundations

/-- The coefficient and degree are fixed before all circuit and PRF parameters. -/
theorem Foundations.Yao.impl_existsC_uniform :
    ∃ C e : ℕ, ∀ (p : Garbling.Params) (k κ ι : ℕ),
      ∀ (g : Impl PRF.sig) (F : List Bool → List Bool → List Bool),
      Yao.PRFComputes (Yao.prfParams k κ ι) g F → PRF.WellFormed (Yao.prfParams k κ ι) g →
      ∃ impl : Impl Garbling.sig, Yao.LawsC p ι κ F impl ∧ Garbling.cost impl ≤ C * (p.secBits + p.inputs + p.gates + p.outputs + k + κ + ι + 1) ^ e * PRF.cost g ^ e := by
  sorry
