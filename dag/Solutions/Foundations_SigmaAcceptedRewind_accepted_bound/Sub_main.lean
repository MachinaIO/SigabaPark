import Definitions.Def_Foundations_SigmaAcceptedRewind

open SigabaNeo Cslib Turing MultiTapeMachine Foundations Foundations.SigmaMachineRewind
open Foundations.SigmaAcceptedRewind
open scoped ENNReal
variable {C : Type} [Fintype C] [Nonempty C] [DecidableEq C] (tag : W → C) (ok : W → Bool)

/-- Accepted bound for the compiled machine. -/
theorem solution {k n : ℕ} (N : MultiTapePTM k Bool (Fin n)) (stop : Fin n → Bool) (T : ℕ)
    (x : W) (F : Machine) (win : W → Bool) (κ : ℝ) (floor : ((Fintype.card C : ℝ≥0∞)⁻¹).toReal ≤ κ)
    (hit : ∀ s∈(first N stop T x).support,∀ c,((rest N x s).map (visible tag ok) (some c)).toReal ≤ κ)
    (sound : ∀ s∈(first N stop T x).support,∀ a∈(rest N x s).support,∀ b∈(rest N x s).support,
      ok a=true → ok b=true → tag a≠tag b → ((F.run (encodeTuple [a,b])).map win) true=1) :
    let ε := (((Machine.ofPTM N T).run x).map ok true).toReal
    ε^2-κ*ε ≤ (((attack N stop T F).run x).map win true).toReal := by
  exact Foundations.SigmaAcceptedRewind.reduction tag ok N stop T x F win κ floor hit sound
