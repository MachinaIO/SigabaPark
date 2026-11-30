import Definitions.Def_Foundations_Impl_Yao_Bits
import Theorems.Thm_Foundations_Yao_impl_exists
import Theorems.Thm_Foundations_Yao_reduction_exists

open SigabaNeo Foundations

theorem solution (p : Garbling.Params) (k κ ι : ℕ) (hs : p.gates ≤ 2 ^ ι) :
    ∃ C e c e' : ℕ, 1 ≤ e' ∧ ∀ (g : Impl PRF.sig) (F : List Bool → List Bool → List Bool),
      Yao.PRFComputes (Yao.prfParams k κ ι) g F → PRF.WellFormed (Yao.prfParams k κ ι) g →
      ∃ impl : Impl Garbling.sig, Yao.Laws p ι κ F impl ∧ Garbling.cost impl ≤ C * PRF.cost g ^ e ∧
        Garbling.Correct p impl ∧ Garbling.OutputSimulatable p impl ∧
        (PRF.Secure (Yao.prfParams k κ ι) g →
          (2 : ℝ) ^ (p.secBits * e') * (4 * (Yao.nW p : ℝ) ^ 2 * ((c * PRF.cost g ^ e' : ℕ) : ℝ)) ≤
            2 ^ k →
          Garbling.Oblivious p impl) := by
  obtain ⟨C, e, himpl⟩ := Yao.impl_exists p k κ ι
  obtain ⟨c, e', he', hred⟩ := Yao.reduction_exists p k κ ι
  refine ⟨C, e, c, e', he', fun g F hc hw => ?_⟩
  obtain ⟨impl, hl, hcost⟩ := himpl g F hc hw
  have hF := Yao.fLen_of hc hw
  refine ⟨impl, hl, hcost, Yao.correct hl hF, Yao.outputSimulatable hl hF, fun hsec hpar => ?_⟩
  refine Yao.oblivious_of_reduction_poly hl hc hw hs hsec (c * PRF.cost g ^ e') e' he'
    (fun A j b => ?_) hpar
  obtain ⟨B, hB, hBc⟩ := hred g F hc A j b
  exact ⟨B, hB, hBc⟩
