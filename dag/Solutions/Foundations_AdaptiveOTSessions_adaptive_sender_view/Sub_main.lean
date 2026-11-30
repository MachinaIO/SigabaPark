import Definitions.Def_Foundations_AdaptiveOTPrivacy

open SigabaNeo Cslib Foundations Foundations.AdaptiveOTSessions
open scoped ENNReal

theorem solution {n : ℕ} {X : Type} (choose₀ choose₁ : X → PMF (Fin n))
    (view : Fin n → X → PMF X) (sim : X → PMF X) (ε : ℝ≥0∞)
    (h : ∀ i x, Probability.CloseTo (view i x) (sim x) ε) (T : ℕ) (x : X) :
    Probability.CloseTo (sessions (senderStep choose₀ view) T x)
      (sessions (senderStep choose₁ view) T x) (T*ε+T*ε) := by
  exact Foundations.AdaptiveOTSessions.sender_privacy choose₀ choose₁ view sim ε h T x
