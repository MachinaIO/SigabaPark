import Definitions.Def_Foundations_Yao_Standalone

open Foundations Foundations.Yao.Standalone
open SigabaNeo Garbling Yao

/-- The explicit four-machine garbling implementation has uniform cost and satisfies the standalone security properties given the remaining authenticity reduction. -/
theorem Foundations.Yao.Standalone.security_of_authReduction :
    ∃ K d Co eo : ℕ, 1 ≤ eo ∧ ∀ (Ca ea : ℕ), 1 ≤ ea →
    ∀ (p : Params) (k κ ι : ℕ) (g : Impl PRF.sig) (F : List Bool → List Bool → List Bool),
    PRFComputes (prfParams k κ ι) g F → PRF.WellFormed (prfParams k κ ι) g →
    p.gates < 2^ι → PRF.Secure (prfParams k κ ι) g →
    (∀ (A : Machine 1) (j : Fin (nW p)), ∃ B : Machine 1,
      AuthReductionLaw p ι κ F k A B j ∧ B.cost ≤ factor p k κ ι g Ca ea*A.cost^ea) →
    (2:ℝ)^(p.secBits*eo)*(4*(nW p:ℝ)^2*factor p k κ ι g Co eo) ≤ 2^k →
    (2:ℝ)^(p.secBits*(ea+1))*(4*(nW p:ℝ)^2*factor p k κ ι g Ca ea) ≤ 2^k →
    (2:ℝ)^p.secBits*(((nW p:ℝ)+2)*p.outputs) ≤ 2^κ →
    let I := GarbleCost.impl p k κ ι g
    Garbling.cost I ≤ factor p k κ ι g K d ∧ LawsC p ι κ F I ∧ Correct p I ∧
      Oblivious p I ∧ Authentic p I ∧ OutputSimulatable p I := by
  sorry
