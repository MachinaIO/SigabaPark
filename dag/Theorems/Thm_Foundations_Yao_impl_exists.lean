import Definitions.Def_Foundations_Impl_Yao_Bits

open SigabaNeo Foundations

theorem Foundations.Yao.impl_exists (p : Garbling.Params) (k κ ι : ℕ) :
    ∃ C e : ℕ, ∀ (g : Impl PRF.sig) (F : List Bool → List Bool → List Bool),
      Yao.PRFComputes (Yao.prfParams k κ ι) g F → PRF.WellFormed (Yao.prfParams k κ ι) g →
      ∃ impl : Impl Garbling.sig, Yao.Laws p ι κ F impl ∧ Garbling.cost impl ≤ C * PRF.cost g ^ e := by
  sorry
