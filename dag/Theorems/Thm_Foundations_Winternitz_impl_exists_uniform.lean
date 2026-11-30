import Definitions.Def_Foundations_Winternitz_EncoderMachine

open SigabaNeo Foundations

/-- The fixed exponent bounds all three algorithms including the supplied message encoder. -/
theorem Foundations.Winternitz.impl_exists_uniform : ∃ K d : ℕ, ∀ (p : Winternitz.Params) (k t : ℕ) (P : List Bool → List ℕ) (E : Machine),
    Winternitz.EncoderLaw p P E → Winternitz.IntoRange p.msgLen p.iters p.chains P → 0 < p.len →
    ∀ (g : Impl IterOneWay.sig) (f : List Bool → List Bool),
    Lamport.Computes (Winternitz.owParams k p) g f → Winternitz.LenPres p.len f →
    ∃ impl : Impl Signature.sig, Winternitz.IsWinternitzN p P f impl ∧
      Signature.cost impl ≤ K * Winternitz.uniformSize p k t E g ^ d := by
  sorry
