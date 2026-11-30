import Definitions.Def_Foundations_Lamport_SecurityN

open SigabaNeo Foundations

/-- Both the polynomial overhead and the sixth power of the evaluation cost are fixed before the parameters. -/
theorem Foundations.Lamport.reduction_exists_uniform : ∃ K d : ℕ, ∀ (p : Lamport.Params) (k t : ℕ),
    1 ≤ p.msgLen → 2 * p.msgLen ≤ 2 ^ t →
    ∀ (g : Impl IterOneWay.sig) (f : List Bool → List Bool),
      Lamport.Computes (Lamport.owParams k p.len) g f →
      (∀ x : List Bool, x.length = p.len → (f x).length = p.len) →
      ∀ A : Machine 1, ∃ B : Machine 1,
        Lamport.ReductionLawN p (Lamport.owParams k p.len) g f
          (NumberKit.expSampler (2 * p.msgLen) t) A B ∧
        B.cost ≤ K * (p.secBits + p.len + p.msgLen + k + t + 1) ^ d * IterOneWay.cost g ^ 6 * A.cost := by
  sorry
