import Definitions.Def_Foundations_GQIdentificationGame

open SigabaNeo Cslib Foundations
open Foundations.IDDirectBridge Foundations.GQThreeChannel Foundations.GQIdentificationGame Foundations.GQTape

/-- The actual ID.exp with finite-bit keys is bounded by the RSA inverter on a uniform challenge, the inverse challenge count and the sampler defect. -/
theorem solution (p : ID.Params) (I : Impl ID.sig) (w h l r e s : ℕ) [NeZero (l*r)]
    (hlp : l.Prime) (hrp : r.Prime) (apart : l≠r) (hw : l*r<2^w) (tight : 2^w≤2*(l*r))
    (hh : 0<h) (hp : e.Prime) (cop : (Nat.card (U (l*r))).Coprime e)
    (keep : W → W) (hl : ∀ y : U (l*r),Laws p I h (word w y) keep (Good w h e keep y))
    (gen : ID.gen p I=(GQSample.coins w s (l*r)).map (key w e)) (A : Machine 3) :
    prob (ID.exp p I ID.Attack.direct A) (fun x => x.2.won=true) ≤
      (1/2:ℝ)^s+1/2^h+Real.sqrt (((Probability.PMF.uniformOfFintype (U (l*r))).bind (solve p w h (l*r) e A)) true).toReal := by
  exact Foundations.GQIdentificationGame.finite_bits p I w h l r e s hlp hrp apart hw tight hh hp cop keep hl gen A
