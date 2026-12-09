import Definitions.Def_Foundations_ThresholdSpanSharing

open Foundations.ThresholdSpanSharing

theorem solution {F R I : Type} [Field F] [AddCommGroup R] [Module F R] [Fintype R]
    (M : I → Form F R) (J : Finset I) :
    (accepts M J → ∃ c : J → F, ∀ a r, (∑ j, c j*M j (a,r))=a) ∧
    (¬accepts M J → ∀ a b : F, view M J a = view M J b) ∧
    (¬accepts M J → ∃ e : (F × R) ≃ₗ[F] (F × R), (∀ v, (e v).1=v.1) ∧
      (∀ j : J, M j (e (1,0))=0) ∧ ∀ S a, view (fun i => (M i).comp e.toLinearMap) S a = view M S a) := by
  exact ⟨reconstruct M J,privacy M J,independent_basis M J⟩
