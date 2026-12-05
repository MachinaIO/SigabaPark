import Definitions.Def_Foundations_Impl_Yao_Bits

open SigabaNeo Foundations

theorem solution (p : Garbling.Params) (k κ ι : ℕ)
    (F : List Bool → List Bool → List Bool) (g : Impl PRF.sig)
    (hc : Yao.PRFComputes (Yao.prfParams k κ ι) g F) (hw : PRF.WellFormed (Yao.prfParams k κ ι) g)
    (impl : Impl Garbling.sig) (hl : Yao.Laws p ι κ F impl) :
    Garbling.Correct p impl ∧ Garbling.OutputSimulatable p impl :=
  ⟨Yao.correct hl (Yao.fLen_of hc hw), Yao.outputSimulatable hl (Yao.fLen_of hc hw)⟩
