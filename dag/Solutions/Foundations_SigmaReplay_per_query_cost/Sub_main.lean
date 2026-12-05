import Definitions.Def_Foundations_SigmaReplay

open Foundations.SigmaReplay

/-- Theorem 19.24, conditional cost bound. Each output position incurs at most two expected replays, including the low-probability case under the finite cap. -/
theorem solution (N K : ℕ) (hN : 0<N) (hK : K≤N) (γ p : ℝ)
    (hγ : 0≤γ) (hp : 0≤p) (hp' : p≤1) (hit : γ-1/(N:ℝ)≤p) :
    γ*waiting p K ≤ 2 := by
  exact per_query N K hN hK γ p hγ hp hp' hit
