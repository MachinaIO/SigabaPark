import Definitions.Def_Foundations_Impl_PRGParallel

open SigabaNeo Foundations

theorem Foundations.PRGPar.reduction_exists (p : PRG.Params) (n secBits' t : ℕ) :
    ∃ F : ℕ, ∀ (g : Impl PRG.sig) (f : List Bool → List Bool), PRGPar.Computes p g f →
      (∀ s : List Bool, s.length = p.seedLen → (f s).length = p.outLen) →
      ∀ A : Machine, ∃ B : Machine,
        PRGPar.ReductionLaw p n secBits' t f A B ∧ B.cost ≤ F * PRG.cost g ^ n * A.cost := by
  sorry
