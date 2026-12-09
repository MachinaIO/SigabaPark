import Definitions.Def_Foundations_Impl_Yao_Bits

open SigabaNeo Foundations

/-- The same coefficient and degree must bound every shape, PRF, and adversary. The explicit size factor grows polynomially in the unary parameters. -/
theorem Foundations.Yao.reduction_exists_uniform :
    ∃ C e : ℕ, 1 ≤ e ∧ ∀ (p : Garbling.Params) (k κ ι : ℕ),
      ∀ (g : Impl PRF.sig) (F : List Bool → List Bool → List Bool),
      Yao.PRFComputes (Yao.prfParams k κ ι) g F →
      ∀ (A : Machine 1) (j : Fin (Yao.nW p)) (b : Bool), ∃ B : Machine 1,
        Yao.ReductionLaw p ι κ F k A B j b ∧ B.cost ≤ C * (p.secBits + p.inputs + p.gates + p.outputs + k + κ + ι + 1) ^ e * PRF.cost g ^ e * A.cost ^ e := by
  sorry
