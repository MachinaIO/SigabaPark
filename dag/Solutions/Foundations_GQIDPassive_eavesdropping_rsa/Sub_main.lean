import Definitions.Def_Foundations_GQIDPassive

open SigabaNeo Cslib Foundations
open Foundations.GQTape Foundations.GQIDImpl Foundations.GQIDPassive

/-- The four-channel GQ identification experiment reduces to the explicit uniform-unit RSA inverter, charging two unit sampler errors for each transcript query and one error for the key. -/
theorem solution (p : ID.Params) (k h l r e s : ℕ) [NeZero (l*r)]
    (hl : l.Prime) (hr : r.Prime) (apart : l≠r) (hw : l*r<2^(k+1)) (tight : 2^(k+1)≤2*(l*r))
    (he : e<2^(k+1)) (hh : 0<h) (hlen : h≤k+1) (hp : e.Prime)
    (cop : (Nat.card (U (l*r))).Coprime e) (A : Machine 4) :
    prob (ID.exp p (impl p k h (l*r) e s) ID.Attack.eavesdropping A) (fun v => v.2.won=true) ≤
      (1/2:ℝ)^s+1/2^h+Real.sqrt (((Probability.PMF.uniformOfFintype (U (l*r))).bind
        (GQThreeChannel.solve p (k+1) h (l*r) e (relay p k h (l*r) e s A))) true).toReal+
        A.time*(2*(1/2:ℝ)^s) := by
  exact Foundations.GQIDPassive.security p k h l r e s hl hr apart hw tight he hh hlen hp cop A
