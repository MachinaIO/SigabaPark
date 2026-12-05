import Definitions.Def_Foundations_GQThreeChannel

open SigabaNeo Cslib Foundations
open Foundations.IDDirectBridge Foundations.GQThreeChannel Foundations.GQTape

/-- An arbitrary three-channel impersonator in the honestly keyed direct game gives an actual inverter on uniform RSA units. -/
theorem solution (p : ID.Params) (I : Impl ID.sig) (w h n e : ℕ) [NeZero n]
    (hn : 1<n) (hw : n<2^w) (hh : 0<h) (hp : e.Prime) (cop : (Nat.card (U n)).Coprime e)
    (keep : W → W) (hl : ∀ y : U n,Laws p I h (word w y) keep (Good w h e keep y)) (A : Machine 3) :
    let U₀ := Probability.PMF.uniformOfFintype (U n)
    let ε := (U₀.bind (honest p I w n e A) true).toReal
    ε^2-ε/2^h≤(U₀.bind (solve p w h n e A) true).toReal := by
  exact Foundations.GQThreeChannel.uniform p I w h n e hn hw hh hp cop keep hl A
