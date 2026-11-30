import Definitions.Def_Foundations_Impl_Winternitz

open SigabaNeo Foundations

theorem Foundations.Winternitz.reduction_exists_loop (p : Winternitz.Params) (k t : ℕ)
    (P : List Bool → List ℕ) (hR : Winternitz.IntoRange p.msgLen p.iters p.chains P) (hn : 0 < p.len) :
    ∃ F : ℕ, ∀ (g : Impl IterOneWay.sig) (f : List Bool → List Bool),
      Lamport.Computes (Winternitz.owParams k p) g f → Winternitz.LenPres p.len f →
      ∀ A : Machine 1, ∃ B : Machine 1,
        Winternitz.ReductionLaw p (Winternitz.owParams k p) g f P
          (NumberKit.expSampler (p.chains * p.iters) t) A B ∧
        B.cost ≤ F * IterOneWay.cost g ^ 6 * A.cost := by
  sorry
