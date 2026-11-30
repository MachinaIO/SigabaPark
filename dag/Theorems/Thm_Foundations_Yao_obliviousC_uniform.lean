import Definitions.Def_Foundations_Yao_SecurityC

open SigabaNeo Foundations

theorem Foundations.Yao.obliviousC_uniform : ∃ C e : ℕ, 1 ≤ e ∧ ∀ (p : Garbling.Params) (k κ ι : ℕ)
    (g : Impl PRF.sig) (F : List Bool → List Bool → List Bool),
    Yao.PRFComputes (Yao.prfParams k κ ι) g F →
    PRF.WellFormed (Yao.prfParams k κ ι) g → p.gates ≤ 2^ι →
    PRF.Secure (Yao.prfParams k κ ι) g →
    let c := C*(p.secBits+p.inputs+p.gates+p.outputs+k+κ+ι+1)^e*(PRF.cost g)^e
    (2 : ℝ)^(p.secBits*e)*(4*(Yao.nW p : ℝ)^2*c) ≤ 2^k →
    Garbling.Oblivious p (Yao.GarbleCost.impl p k κ ι g) := by
  sorry
