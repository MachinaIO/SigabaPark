import Definitions.Def_Foundations_Yao_PrepCost

open SigabaNeo Foundations

theorem solution (p : Garbling.Params) (k κ ι : ℕ) :
    ∃ C e : ℕ, 1 ≤ e ∧ ∀ (g : Impl PRF.sig) (F : List Bool → List Bool → List Bool),
      Yao.PRFComputes (Yao.prfParams k κ ι) g F →
      ∀ (A : Machine 1) (j : Fin (Yao.nW p)) (b : Bool), ∃ B : Machine 1,
        Yao.ReductionLaw p ι κ F k A B j b ∧ B.cost ≤ C * PRF.cost g ^ e * A.cost ^ e := by
  obtain ⟨C,e,he,h⟩ := Yao.PrepCost.uniform
  exact ⟨C*(p.secBits+p.inputs+p.gates+p.outputs+k+κ+ι+1)^e,e,he,h p k κ ι⟩
