import Definitions.Def_Foundations_Lamport_Reduction
import Theorems.Thm_Foundations_LamportR_qFetchKit_exists
import Theorems.Thm_Foundations_LamportR_handlerKit_exists

open SigabaNeo Foundations

theorem solution (p : Lamport.Params) (k t : ℕ) :
    ∃ F : ℕ, ∀ (g : Impl IterOneWay.sig) (f : List Bool → List Bool),
      Lamport.Computes (Lamport.owParams k p.len) g f →
      (∀ x : List Bool, x.length = p.len → (f x).length = p.len) →
      ∀ A : Machine 1, ∃ B : Machine 1,
        Lamport.ReductionLawN p (Lamport.owParams k p.len) g f
          (NumberKit.expSampler (2 * p.msgLen) t) A B ∧
        B.cost ≤ F * IterOneWay.cost g ^ (2 * p.msgLen) * A.cost := by
  obtain ⟨c, ⟨QK⟩⟩ := LamportR.qFetchKit_exists
  exact LamportR.reduction_of_kits QK (fun p => (LamportR.handlerKit_exists p).some) p k t
