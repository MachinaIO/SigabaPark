import Definitions.Def_Foundations_SigmaMachineRewind

open SigabaNeo Cslib Turing MultiTapeMachine Foundations Foundations.SigmaMachineRewind
variable {k n : ℕ} (N : MultiTapePTM k Bool (Fin n)) (stop : Fin n → Bool) (T : ℕ) (x : W)

/-- The clocked two-pass tape extractor, its original one-pass marginal, exact execution law, cost and atom-sensitive security. -/
theorem solution {C : Type} [Finite C] [DecidableEq C] (F : Machine) (ok witness : W → Bool)
    (ch : Snap k n x → PMF C) (ans : Snap k n x → C → PMF W) (κ : ℝ)
    (atom : ∀ s∈(first N stop T x).support,∀ c,(ch s c).toReal ≤ κ)
    (split : ∀ s∈(first N stop T x).support,rest N x s=(ch s).bind (ans s))
    (extract : ∀ s∈(first N stop T x).support,∀ c∈(ch s).support,∀ d∈(ch s).support,
      ∀ a∈(ans s c).support,∀ b∈(ans s d).support,
      ok a=true → ok b=true → c≠d → ((F.run (encodeTuple [a,b])).map witness) true=1) :
    let ε := (((Machine.ofPTM N T).run x).map ok true).toReal
    ε^2-κ*ε ≤ (((attack N stop T F).run x).map witness true).toReal := by
  exact Foundations.SigmaMachineRewind.security N stop T x F ok witness ch ans κ atom split extract
