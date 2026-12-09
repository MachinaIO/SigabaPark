import Definitions.Def_Foundations_GQSample

open SigabaNeo Foundations SigabaNeo.Lattices.Algo Cslib
open Foundations.GQSample Foundations.NumberKit

/-- Bounded fair-bit rejection sampling of units modulo a public RSA modulus. -/
theorem solution (p q W s : ℕ) [NeZero (p*q)] (hp : p.Prime) (hq : q.Prime)
    (hd : p≠q) (hw : p*q<2^W) (tight : 2^W ≤ 2*(p*q)) :
    Dominated (coins W s (p*q)) (Probability.PMF.uniformOfFintype (ZMod (p*q))ˣ) 1 ((1/2:ℝ)^s) := by
  exact Foundations.GQSample.sampling_error p q W s hp hq hd hw tight
