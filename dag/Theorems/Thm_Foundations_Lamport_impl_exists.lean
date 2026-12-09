import Definitions.Def_Foundations_Impl_Lamport

open SigabaNeo Foundations

theorem Foundations.Lamport.impl_exists (p : Lamport.Params) (k : ℕ) :
    ∃ C : ℕ, ∀ (g : Impl IterOneWay.sig) (f : List Bool → List Bool),
      Lamport.Computes (Lamport.owParams k p.len) g f →
      ∃ impl : Impl Signature.sig, Lamport.IsLamport p f impl ∧
        Signature.cost impl ≤ C * IterOneWay.cost g := by
  sorry
