import Definitions.Def_Foundations_LamportUniformR

open SigabaNeo Foundations

/-- Both the polynomial overhead and the sixth power of the evaluation cost are fixed before the parameters. -/
theorem solution : ∃ K d : ℕ, ∀ (p : Lamport.Params) (k t : ℕ),
    1 ≤ p.msgLen → 2 * p.msgLen ≤ 2 ^ t →
    ∀ (g : Impl IterOneWay.sig) (f : List Bool → List Bool),
      Lamport.Computes (Lamport.owParams k p.len) g f →
      (∀ x : List Bool, x.length = p.len → (f x).length = p.len) →
      ∀ A : Machine 1, ∃ B : Machine 1,
        Lamport.ReductionLawN p (Lamport.owParams k p.len) g f
          (NumberKit.expSampler (2 * p.msgLen) t) A B ∧
        B.cost ≤ K * (p.secBits + p.len + p.msgLen + k + t + 1) ^ d * IterOneWay.cost g ^ 6 * A.cost := by
  obtain ⟨K,d,h⟩ := LamportUniformR.overhead_uniform
  refine ⟨K,d,fun p k t hv _ g f hf hfl A => ?_⟩
  let G := g.machine IterOneWay.Alg.eval
  refine ⟨LamportUniformR.machine p k t G A,LamportUniformR.machine_law p k t g f hv hf hfl A,?_⟩
  exact (LamportUniformR.machine_cost p k t G A hv).trans
    (Nat.mul_le_mul_right A.cost (Nat.mul_le_mul_right (G.cost^6) (h p k t)))
