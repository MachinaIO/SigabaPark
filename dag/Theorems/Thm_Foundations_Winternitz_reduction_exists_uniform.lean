import Definitions.Def_Foundations_Winternitz_EncoderMachine
import Definitions.Def_Foundations_Winternitz_ReductionOne

open SigabaNeo Foundations

/-- Runs the position-guessing reduction with one re-entered evaluator, one encoder, and one adversary. -/
theorem Foundations.Winternitz.reduction_exists_uniform : ∃ K d : ℕ, ∀ (p : Winternitz.Params) (k t : ℕ) (P : List Bool → List ℕ) (E : Machine),
    Winternitz.EncoderLaw p P E → Winternitz.IntoRange p.msgLen p.iters p.chains P →
    0 < p.len → 0 < p.iters → 0 < p.chains * p.iters →
    ∀ (g : Impl IterOneWay.sig) (f : List Bool → List Bool),
    Lamport.Computes (Winternitz.owParams k p) g f → Winternitz.LenPres p.len f →
    ∀ A : Machine 1, ∃ B : Machine 1,
      Winternitz.ReductionLaw1 p (Winternitz.owParams k p) g f P
        (NumberKit.expSampler (p.chains * p.iters) t) A B ∧
      B.cost ≤ K * Winternitz.uniformSize p k t E g ^ d * A.cost := by
  sorry
