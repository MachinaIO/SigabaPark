import Definitions.Def_Foundations_Lamport_SecurityN

open SigabaNeo Foundations

theorem Foundations.Lamport.oneTime_spec_N (p : Lamport.Params) (k t : ℕ) (hv : 1 ≤ p.msgLen)
    (ht : 2 * p.msgLen ≤ 2 ^ t) :
    ∃ C F : ℕ, ∀ g : Impl IterOneWay.sig,
      IterOneWay.WellDefined (Lamport.owParams k p.len) g →
      ∃ impl : Impl Signature.sig,
        Signature.cost impl ≤ C * IterOneWay.cost g ^ (2 * p.msgLen) ∧
        Signature.Correct (Lamport.sigParams p) impl ∧
        (IterOneWay.OneWayOnIterates (Lamport.owParams k p.len) g →
          (2 : ℝ) ^ p.secBits * (Lamport.posFactor (2 * p.msgLen) t *
            ((F * IterOneWay.cost g ^ (2 * p.msgLen) : ℕ) : ℝ)) ≤ 2 ^ k →
            Signature.QTimeSecure 1 (Lamport.sigParams p) impl) := by
  sorry
