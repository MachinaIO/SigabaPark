import Definitions.Def_Foundations_Winternitz_EncoderMachine

open SigabaNeo Foundations

/-- With fixed lengths, sampling width and machine costs, the polynomial loss is eventually
dominated by the exponential one-way security budget. The two constants precede every parameter. -/
theorem Foundations.Winternitz.oneTime_spec_uniform :
    ∃ K d : ℕ, ∀ (p : Winternitz.Params) (k t : ℕ) (P : List Bool → List ℕ) (E : Machine),
    0 < p.msgLen → 0 < p.len → 0 < p.iters → p.chains * p.iters ≤ 2 ^ t →
    Winternitz.IntoRange p.msgLen p.iters p.chains P → Winternitz.DominationFree p.msgLen P →
    Winternitz.EncoderLaw p P E →
    ∀ g : Impl IterOneWay.sig, IterOneWay.WellDefined (Winternitz.owParams k p) g →
    (∀ x x' : List Bool, x.length = p.len → x'.length = p.len →
      IterOneWay.eval (Winternitz.owParams k p) g x =
        IterOneWay.eval (Winternitz.owParams k p) g x' → x = x') →
    ∃ (f : List Bool → List Bool) (impl : Impl Signature.sig),
      Lamport.Computes (Winternitz.owParams k p) g f ∧ Winternitz.IsWinternitzN p P f impl ∧
      Signature.cost impl ≤ K * Winternitz.uniformSize p k t E g ^ d ∧
      Signature.Correct (Winternitz.sigParams p) impl ∧
      (IterOneWay.OneWayOnIterates (Winternitz.owParams k p) g →
        (2 : ℝ) ^ p.secBits * (Lamport.posFactor (p.chains * p.iters) t *
          ((K * Winternitz.uniformSize p k t E g ^ d : ℕ) : ℝ)) ≤ 2 ^ k →
        Signature.QTimeSecure 1 (Winternitz.sigParams p) impl) := by
  sorry
