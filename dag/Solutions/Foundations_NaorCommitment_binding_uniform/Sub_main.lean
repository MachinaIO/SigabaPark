import Definitions.Def_Foundations_Impl_NaorCommitment

open SigabaNeo Foundations NaorCommitment

theorem solution (sec k n : ℕ) (G : List Bool → List Bool) (I : Impl Commitment.sig)
    (h : Laws sec k n G I) :
    Commitment.Correct (params sec) I ∧
    (∀ A : Machine, prob (Commitment.bindExp (params sec) I A) (· = true) ≤ (2:ℝ)^(2*k)/2^n) ∧
    (sec + 2*k ≤ n → Commitment.Binding (params sec) I) := by
  exact ⟨correct h,binding_probability h,binding h⟩
