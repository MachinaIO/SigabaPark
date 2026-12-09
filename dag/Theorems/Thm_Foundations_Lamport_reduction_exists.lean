import Definitions.Def_Foundations_Impl_Lamport

open SigabaNeo Foundations

theorem Foundations.Lamport.reduction_exists (p : Lamport.Params) (k t : ℕ) :
    ∃ F : ℕ, ∀ (g : Impl IterOneWay.sig) (f : List Bool → List Bool),
      Lamport.Computes (Lamport.owParams k p.len) g f →
      ∀ A : Machine 1, ∃ B : Machine 1,
        Lamport.ReductionLaw p (Lamport.owParams k p.len) g f
          (NumberKit.expSampler (2 * p.msgLen) t) A B ∧
        B.cost ≤ F * IterOneWay.cost g * A.cost := by
  sorry
