import Definitions.Def_Foundations_Lamport_Machines

open SigabaNeo Foundations

theorem Foundations.Lamport.impl_exists_poly (p : Lamport.Params) (k : ℕ) :
    ∃ C : ℕ, ∀ (g : Impl IterOneWay.sig) (f : List Bool → List Bool),
      Lamport.Computes (Lamport.owParams k p.len) g f →
      (∀ x : List Bool, x.length = p.len → (f x).length = p.len) →
      ∃ impl : Impl Signature.sig, Lamport.IsLamportN p f impl ∧
        Signature.cost impl ≤ C * IterOneWay.cost g ^ (2 * p.msgLen) := by
  sorry
