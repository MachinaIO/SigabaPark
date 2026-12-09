import Definitions.Def_Foundations_SigmaLabeledRewind

open SigabaNeo Cslib Turing MultiTapeMachine Foundations Foundations.SigmaMachineRewind
open Foundations.SigmaLabeledRewind
variable {C : Type} (tag : W → C)

/-- Disintegration by a recorded challenge yields the extraction bound from the actual continuation without an assumed answer kernel. -/
theorem solution [Finite C] [DecidableEq C] {k n : ℕ} (N : MultiTapePTM k Bool (Fin n))
    (stop : Fin n → Bool) (T : ℕ) (x : W) (F : Machine) (ok witness : W → Bool) (κ : ℝ)
    (atom : ∀ s∈(first N stop T x).support,∀ c,((rest N x s).map tag c).toReal ≤ κ)
    (sound : ∀ s∈(first N stop T x).support,∀ a∈(rest N x s).support,∀ b∈(rest N x s).support,
      ok a=true → ok b=true → tag a≠tag b → ((F.run (encodeTuple [a,b])).map witness) true=1) :
    let ε := (((Machine.ofPTM N T).run x).map ok true).toReal
    ε^2-κ*ε ≤ (((attack N stop T F).run x).map witness true).toReal := by
  exact Foundations.SigmaLabeledRewind.reduction tag N stop T x F ok witness κ atom sound
