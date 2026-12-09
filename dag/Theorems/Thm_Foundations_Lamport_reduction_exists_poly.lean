import Definitions.Def_Foundations_Lamport_SecurityN

open SigabaNeo Foundations

theorem Foundations.Lamport.reduction_exists_poly (p : Lamport.Params) (k t : ℕ) :
    ∃ F : ℕ, ∀ (g : Impl IterOneWay.sig) (f : List Bool → List Bool),
      Lamport.Computes (Lamport.owParams k p.len) g f →
      (∀ x : List Bool, x.length = p.len → (f x).length = p.len) →
      ∀ A : Machine 1, ∃ B : Machine 1,
        Lamport.ReductionLawN p (Lamport.owParams k p.len) g f
          (NumberKit.expSampler (2 * p.msgLen) t) A B ∧
        B.cost ≤ F * IterOneWay.cost g ^ (2 * p.msgLen) * A.cost := by
  sorry
