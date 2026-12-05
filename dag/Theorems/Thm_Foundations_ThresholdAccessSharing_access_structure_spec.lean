import Definitions.Def_Foundations_ThresholdAccessSharing

open Foundations.ThresholdAccessSharing

theorem Foundations.ThresholdAccessSharing.access_structure_spec {q N : ℕ} [Fact q.Prime] (A : Family N) (h : ∀ S : A, S.val.Nonempty) :
    (∀ (a : ZMod q) (r : Coins q A) (S : A), (∑ i : S.val, share h a r i ⟨S,i.property⟩)=a) ∧
    (∀ L : Finset (Fin N), (∀ S : A, ¬ S.val ⊆ L) → ∀ a b : ZMod q, view h a L=view h b L) := by
  sorry
