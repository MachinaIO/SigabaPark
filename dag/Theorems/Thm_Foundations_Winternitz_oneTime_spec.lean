import Definitions.Def_Foundations_Impl_Winternitz

open SigabaNeo Foundations

theorem Foundations.Winternitz.oneTime_spec (p : Winternitz.Params) (P : List Bool → List ℕ)
    (k t : ℕ) (hv : 1 ≤ p.msgLen) (hn : 0 < p.len) (hR : Winternitz.IntoRange p.msgLen p.iters p.chains P)
    (hDF : Winternitz.DominationFree p.msgLen P) (ht : p.chains * p.iters ≤ 2 ^ t) :
    ∃ C F : ℕ, ∀ g : Impl IterOneWay.sig,
      IterOneWay.WellDefined (Winternitz.owParams k p) g →
      (∀ x x' : List Bool, x.length = p.len → x'.length = p.len →
        IterOneWay.eval (Winternitz.owParams k p) g x =
          IterOneWay.eval (Winternitz.owParams k p) g x' → x = x') →
      ∃ impl : Impl Signature.sig,
        Signature.cost impl ≤ C * IterOneWay.cost g ^ 6 ∧
        Signature.Correct (Winternitz.sigParams p) impl ∧
        (IterOneWay.OneWayOnIterates (Winternitz.owParams k p) g →
          (2 : ℝ) ^ p.secBits * (Lamport.posFactor (p.chains * p.iters) t *
            ((F * IterOneWay.cost g ^ 6 : ℕ) : ℝ)) ≤ 2 ^ k →
            Signature.QTimeSecure 1 (Winternitz.sigParams p) impl) := by
  sorry
