import Definitions.Def_Foundations_Lamport_SecurityN

open SigabaNeo Foundations

/-- For fixed signature dimensions, sampling width and evaluation cost, the security condition eventually holds as the assumption level grows. -/
theorem Foundations.Lamport.oneTime_spec_uniform : ∃ C c F d : ℕ, ∀ (p : Lamport.Params) (k t : ℕ),
    1 ≤ p.msgLen → 2 * p.msgLen ≤ 2 ^ t →
    ∀ g : Impl IterOneWay.sig, IterOneWay.WellDefined (Lamport.owParams k p.len) g →
      ∃ impl : Impl Signature.sig,
        Signature.cost impl ≤ C * (p.secBits + p.len + p.msgLen + k + 1) ^ c * IterOneWay.cost g ^ 6 ∧
        Signature.Correct (Lamport.sigParams p) impl ∧
        (IterOneWay.OneWayOnIterates (Lamport.owParams k p.len) g →
          (2 : ℝ) ^ p.secBits * (Lamport.posFactor (2 * p.msgLen) t *
            ((F * (p.secBits + p.len + p.msgLen + k + t + 1) ^ d * IterOneWay.cost g ^ 6 : ℕ) : ℝ))
              ≤ 2 ^ k → Signature.QTimeSecure 1 (Lamport.sigParams p) impl) := by
  sorry
