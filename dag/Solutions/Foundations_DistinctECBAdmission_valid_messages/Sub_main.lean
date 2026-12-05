import Definitions.Def_Foundations_DistinctECBAdmission

open Foundations SigabaNeo Cslib Foundations.DistinctECBAdmission

theorem solution (n L T : ℕ) (hn : 0<n) :
    (machine n L T).cost ≤ budget n L T ∧ ∀ w : List Bool, w.length≤T →
    (machine n L T).run w = PMF.pure [valid n L w] ∧
    (valid n L w = true ↔ ∃ xs : List (List Bool), xs.flatten=w ∧ xs.length≤L ∧
      (∀ x∈xs, x.length=n) ∧ xs.Nodup) := by
  exact ⟨cost ..,fun w hw => ⟨law _ _ _ w hw,domain _ _ hn _⟩⟩
