import Definitions.Def_Foundations_Winternitz_Machines

open SigabaNeo Foundations

theorem solution (p : Winternitz.Params) (k : ℕ)
    (P : List Bool → List ℕ) (hR : Winternitz.IntoRange p.msgLen p.iters p.chains P)
    (hn : 0 < p.len) :
    ∃ C : ℕ, ∀ (g : Impl IterOneWay.sig) (f : List Bool → List Bool),
      Lamport.Computes (Winternitz.owParams k p) g f → Winternitz.LenPres p.len f →
      ∃ impl : Impl Signature.sig, Winternitz.IsWinternitzN p P f impl ∧
        Signature.cost impl ≤ C * IterOneWay.cost g ^ 6 :=
  ⟨Winternitz.winternitzC p k P, fun g f hf hfl =>
    ⟨Winternitz.winternitzImpl p k P g, Winternitz.isWinternitzN_impl p k P g f hf hfl hn hR,
      Winternitz.cost_winternitzImpl_le p k P g⟩⟩
