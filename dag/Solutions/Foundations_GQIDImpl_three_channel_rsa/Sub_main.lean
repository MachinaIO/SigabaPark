import Definitions.Def_Foundations_GQIDImpl

open SigabaNeo Cslib Foundations Foundations.GQTape Foundations.GQIDImpl

/-- The GQ identification experiment with the concrete finite-bit key generator and arbitrary three-channel impersonator is bounded by success of the compiled uniform-unit RSA inverter. -/
theorem solution (p : ID.Params) (k h l r e s : ℕ) [NeZero (l*r)] (hl : l.Prime) (hr : r.Prime)
    (apart : l≠r) (hw : l*r<2^(k+1)) (tight : 2^(k+1)≤2*(l*r))
    (he : e<2^(k+1)) (hh : 0<h) (hlen : h≤k+1) (hp : e.Prime) (cop : (Nat.card (U (l*r))).Coprime e)
    (A : Machine 3) :
    prob (ID.exp p (impl p k h (l*r) e s) ID.Attack.direct A) (fun x => x.2.won=true) ≤
      (1/2:ℝ)^s+1/2^h+Real.sqrt (((Probability.PMF.uniformOfFintype (U (l*r))).bind
        (GQThreeChannel.solve p (k+1) h (l*r) e A)) true).toReal := by
  exact Foundations.GQIDImpl.direct p k h l r e s hl hr apart hw tight he hh hlen hp cop A
