import Definitions.Def_Foundations_WinternitzR_Reduction

open SigabaNeo Foundations

theorem solution (p : Winternitz.Params) (k t : ℕ)
    (P : List Bool → List ℕ) (hR : Winternitz.IntoRange p.msgLen p.iters p.chains P)
    (hn : 0 < p.len) (hd : 0 < p.iters) :
    ∃ F : ℕ, ∀ (g : Impl IterOneWay.sig) (f : List Bool → List Bool),
      Lamport.Computes (Winternitz.owParams k p) g f → Winternitz.LenPres p.len f →
      Winternitz.InjOn p.len f →
      ∀ A : Machine 1, ∃ B : Machine 1,
        Winternitz.ReductionLaw1 p (Winternitz.owParams k p) g f P
          (NumberKit.expSampler (p.chains * p.iters) t) A B ∧
        B.cost ≤ F * IterOneWay.cost g ^ 6 * A.cost :=
  WinternitzR.reduction_exists_one_pos p k t P hR hn hd
