import Definitions.Def_Foundations_Lamport_LoopMachines

open SigabaNeo Foundations

theorem solution (p : Lamport.Params) (k : ℕ) :
    ∃ C : ℕ, ∀ (g : Impl IterOneWay.sig) (f : List Bool → List Bool),
      Lamport.Computes (Lamport.owParams k p.len) g f →
      (∀ x : List Bool, x.length = p.len → (f x).length = p.len) →
      ∃ impl : Impl Signature.sig, Lamport.IsLamportN p f impl ∧
        Signature.cost impl ≤ C * IterOneWay.cost g ^ 6 :=
  ⟨Lamport.lamportLoopC p k, fun g f hf hfl =>
    ⟨Lamport.lamportLoopImpl p k g, Lamport.isLamportN_lamportLoopImpl p k g f hf hfl,
      Lamport.cost_lamportLoopImpl_le p k g⟩⟩
