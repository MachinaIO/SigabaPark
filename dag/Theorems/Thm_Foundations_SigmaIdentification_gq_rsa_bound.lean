import Definitions.Def_Foundations_SigmaIdentification

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.SigmaProtocol Foundations.SigmaCompose Foundations.SigmaIdentification Foundations

/-- Examples 19.5–19.6. A GQ eavesdropping adversary yields an explicit inverter on a uniformly sampled RSA unit with the square-root loss. -/
theorem Foundations.SigmaIdentification.gq_rsa_bound (n e : ℕ) [NeZero n] [NeZero e] (hp : e.Prime)
    (hco : (Nat.card (ZMod n)ˣ).Coprime e) (Q : ℕ)
    (A : Impersonator ((ZMod n)ˣ × (Fin Q → (ZMod n)ˣ × Fin e × (ZMod n)ˣ)) (ZMod n)ˣ (Fin e) (ZMod n)ˣ) :
    let P := PreimageSigma.gq n e
    let B := (A.withSimulatedViews P.sim).rewind P.extract
    (Game.succProbability ((asSigma P).eavesdropAttack (gqKeys n e) Q A) : ℝ) ≤
      1 / (e:ℝ) + Real.sqrt (Game.succProbability (rsaGame n e B)) := by
  sorry
