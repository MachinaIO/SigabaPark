import Definitions.Def_Foundations_WinternitzUniformR

open SigabaNeo Foundations

/-- Runs the position-guessing reduction with one re-entered evaluator, one encoder, and one adversary. -/
theorem solution : ∃ K d : ℕ, ∀ (p : Winternitz.Params) (k t : ℕ) (P : List Bool → List ℕ) (E : Machine),
    Winternitz.EncoderLaw p P E → Winternitz.IntoRange p.msgLen p.iters p.chains P →
    0 < p.len → 0 < p.iters → 0 < p.chains * p.iters →
    ∀ (g : Impl IterOneWay.sig) (f : List Bool → List Bool),
    Lamport.Computes (Winternitz.owParams k p) g f → Winternitz.LenPres p.len f →
    ∀ A : Machine 1, ∃ B : Machine 1,
      Winternitz.ReductionLaw1 p (Winternitz.owParams k p) g f P
        (NumberKit.expSampler (p.chains * p.iters) t) A B ∧
      B.cost ≤ K * Winternitz.uniformSize p k t E g ^ d * A.cost := by
  obtain ⟨K,d,h⟩ := WinternitzUniformR.uniform
  refine ⟨K,d,fun p k t P E hE hr hn hd hq g f hf hfl A => ?_⟩
  let G := g.machine IterOneWay.Alg.eval
  refine ⟨WinternitzUniformR.machine p k t E G A,WinternitzUniformR.law p k t P E f g hE hq hr hf hfl hn hd A,?_⟩
  exact (WinternitzUniformR.cost p k t E G A hq).trans (Nat.mul_le_mul_right _ (h p k t E g))
