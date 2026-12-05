import Definitions.Def_Foundations_Yao_SecurityC

open SigabaNeo Foundations

theorem solution (p : Garbling.Params) (k κ ι : ℕ)
    (g : Impl PRF.sig) (F : List Bool → List Bool → List Bool)
    (hc : Yao.PRFComputes (Yao.prfParams k κ ι) g F)
    (hw : PRF.WellFormed (Yao.prfParams k κ ι) g) (hs : p.gates < 2^ι)
    (hsec : PRF.Secure (Yao.prfParams k κ ι) g) (co eo ca ea : ℕ) (ho : 1 ≤ eo) (ha : 1 ≤ ea)
    (hobl : ∀ (A : Machine 1) (j : Fin (Yao.nW p)) (b : Bool), ∃ B : Machine 1,
      Yao.ReductionLaw p ι κ F k A B j b ∧ B.cost ≤ co*A.cost^eo)
    (hauth : ∀ (A : Machine 1) (j : Fin (Yao.nW p)), ∃ B : Machine 1,
      Yao.AuthReductionLaw p ι κ F k A B j ∧ B.cost ≤ ca*A.cost^ea)
    (hpo : (2:ℝ)^(p.secBits*eo)*(4*(Yao.nW p:ℝ)^2*co) ≤ 2^k)
    (hpa : (2:ℝ)^(p.secBits*(ea+1))*(4*(Yao.nW p:ℝ)^2*ca) ≤ 2^k)
    (hst : (2:ℝ)^p.secBits*(((Yao.nW p:ℝ)+2)*p.outputs) ≤ 2^κ) :
    let I := Yao.GarbleCost.impl p k κ ι g
    Yao.LawsC p ι κ F I ∧ Garbling.Correct p I ∧ Garbling.Oblivious p I ∧
      Garbling.Authentic p I ∧ Garbling.OutputSimulatable p I := by
  have hl := Yao.GarbleCost.laws (p := p) hc hw
  have hF := Yao.fLen_of hc hw
  exact ⟨hl,hl.correct hF,hl.oblivious_of_reduction_poly hc hw hs.le hsec co eo ho hobl hpo,
    hl.authentic_of_reduction hc hw hs hsec ca ea ha hauth hpa hst,hl.outputSimulatable hF⟩
