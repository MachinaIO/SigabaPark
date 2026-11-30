import Definitions.Def_Foundations_Impl_Yao_Bits

open SigabaNeo Foundations

/-- The constants precede every parameter. Arbitrarily long tokens in the all-input Encode law disprove this bound for every clock. -/
theorem Foundations.Yao.impl_exists_uniform :
    ∃ C e : ℕ, ∀ (p : Garbling.Params) (k κ ι : ℕ),
      ∀ (g : Impl PRF.sig) (F : List Bool → List Bool → List Bool),
      Yao.PRFComputes (Yao.prfParams k κ ι) g F → PRF.WellFormed (Yao.prfParams k κ ι) g →
      ∃ impl : Impl Garbling.sig, Yao.Laws p ι κ F impl ∧ Garbling.cost impl ≤ C * (p.secBits + p.inputs + p.gates + p.outputs + k + κ + ι + 1) ^ e * PRF.cost g ^ e := by
  sorry
