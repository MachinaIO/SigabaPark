import Definitions.Def_Foundations_Impl_Lamport

open SigabaNeo Foundations

theorem Foundations.Lamport.oneTime_spec (p : Lamport.Params) (k t : ℕ) (hv : 1 ≤ p.msgLen)
    (ht : 2 * p.msgLen ≤ 2 ^ t) :
    ∃ C F : ℕ, ∀ g : Impl IterOneWay.sig, ∃ impl : Impl Signature.sig,
      Signature.cost impl ≤ C * IterOneWay.cost g ∧
      Signature.Correct (Lamport.sigParams p) impl ∧
      (IterOneWay.OneWayOnIterates (Lamport.owParams k p.len) g →
        (2 : ℝ) ^ p.secBits *
            (Lamport.posFactor (2 * p.msgLen) t * ((F * IterOneWay.cost g : ℕ) : ℝ)) ≤ 2 ^ k →
          Signature.QTimeSecure 1 (Lamport.sigParams p) impl) := by
  sorry
