import Definitions.Def_Foundations_ThresholdRSAThreeCPA

open Foundations.ThresholdRSAThree Cslib

theorem solution {n : ℕ} [NeZero n] (e d : ℕ) (h : ∀ x : U n, (x^e)^(d:ℤ)=x)
    {Msg Ct : Type} (encryptBody : U n → Msg → ProbComp Ct) (i : Fin 3) (A : AType n Msg Ct) :
    (∀ u v : ℤ, ∀ x : U n, ∀ j k : Fin 3, j≠k →
      combine j k (response (x^e) (keys d u v j)) (response (x^e) (keys d u v k))=x) ∧
    |(realGame i e d encryptBody A false-realGame i e d encryptBody A true) -
      (reducedGame i e encryptBody A false-reducedGame i e encryptBody A true)| ≤ 2*((d:ℝ)/n^2) := by
  refine ⟨fun u v x j k hj => (recover d u v (x^e) j k hj).trans (h x),?_⟩
  have h₀ := bit_error i e d encryptBody h A false
  have h₁ := bit_error i e d encryptBody h A true
  rw [abs_le] at h₀ h₁ ⊢
  constructor <;> linarith
