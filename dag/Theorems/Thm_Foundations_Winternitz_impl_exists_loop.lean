import Definitions.Def_Foundations_Impl_Winternitz

open SigabaNeo Foundations

theorem Foundations.Winternitz.impl_exists_loop (p : Winternitz.Params) (k : ℕ)
    (P : List Bool → List ℕ) (hR : Winternitz.IntoRange p.msgLen p.iters p.chains P) (hn : 0 < p.len) :
    ∃ C : ℕ, ∀ (g : Impl IterOneWay.sig) (f : List Bool → List Bool),
      Lamport.Computes (Winternitz.owParams k p) g f → Winternitz.LenPres p.len f →
      ∃ impl : Impl Signature.sig, Winternitz.IsWinternitzN p P f impl ∧
        Signature.cost impl ≤ C * IterOneWay.cost g ^ 6 := by
  sorry
