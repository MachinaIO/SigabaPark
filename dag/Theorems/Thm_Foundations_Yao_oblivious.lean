import Definitions.Def_Foundations_Impl_Yao_Bits

open SigabaNeo Foundations

theorem Foundations.Yao.oblivious (p : Garbling.Params) (k κ ι : ℕ) (hs : p.gates ≤ 2 ^ ι) :
    ∃ C e c e' : ℕ, 1 ≤ e' ∧ ∀ (g : Impl PRF.sig) (F : List Bool → List Bool → List Bool),
      Yao.PRFComputes (Yao.prfParams k κ ι) g F → PRF.WellFormed (Yao.prfParams k κ ι) g →
      ∃ impl : Impl Garbling.sig, Yao.Laws p ι κ F impl ∧ Garbling.cost impl ≤ C * PRF.cost g ^ e ∧
        Garbling.Correct p impl ∧ Garbling.OutputSimulatable p impl ∧
        (PRF.Secure (Yao.prfParams k κ ι) g →
          (2 : ℝ) ^ (p.secBits * e') * (4 * (Yao.nW p : ℝ) ^ 2 * ((c * PRF.cost g ^ e' : ℕ) : ℝ)) ≤
            2 ^ k →
          Garbling.Oblivious p impl) := by
  sorry
