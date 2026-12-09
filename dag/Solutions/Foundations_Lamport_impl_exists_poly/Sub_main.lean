import Definitions.Def_Foundations_Lamport_Machines

open SigabaNeo Foundations

theorem solution (p : Lamport.Params) (k : ℕ) :
    ∃ C : ℕ, ∀ (g : Impl IterOneWay.sig) (f : List Bool → List Bool),
      Lamport.Computes (Lamport.owParams k p.len) g f →
      (∀ x : List Bool, x.length = p.len → (f x).length = p.len) →
      ∃ impl : Impl Signature.sig, Lamport.IsLamportN p f impl ∧
        Signature.cost impl ≤ C * IterOneWay.cost g ^ (2 * p.msgLen) :=
  ⟨Lamport.lamportC p k, fun g f hf hfl =>
    ⟨Lamport.lamportImpl p k g, Lamport.isLamportN_lamportImpl p k g f hf hfl,
      Lamport.cost_lamportImpl_le p k g⟩⟩
