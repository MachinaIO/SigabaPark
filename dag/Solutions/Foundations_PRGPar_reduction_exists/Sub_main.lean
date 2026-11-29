import Definitions.Def_Foundations_Impl_PRGParallel_Machines

open SigabaNeo Foundations

theorem solution (p : PRG.Params) (n secBits' t : ℕ) :
    ∃ F : ℕ, ∀ (g : Impl PRG.sig) (f : List Bool → List Bool), PRGPar.Computes p g f →
      (∀ s : List Bool, s.length = p.seedLen → (f s).length = p.outLen) →
      ∀ A : Machine, ∃ B : Machine,
        PRGPar.ReductionLaw p n secBits' t f A B ∧ B.cost ≤ F * PRG.cost g ^ n * A.cost :=
  PRGPar.reduction_exists_of_machines p n secBits' t
