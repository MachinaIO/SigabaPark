import Definitions.Def_Foundations_ThresholdGSSoundness

open Foundations.ThresholdGSSoundness Foundations.ThresholdElGamalFull Cslib.Crypto.Protocols.SecretSharing

theorem Foundations.ThresholdGSSoundness.ddh_consistency {q N : ℕ} [Fact q.Prime] {G M : Type} [CommGroup G] [DecidableEq G]
    (p : Shamir.Params (ZMod q) (Fin N)) (g : G) (hg : Function.Injective (power (q := q) g))
    (order : ∀ v : G, v^q=1) (μ : PMF (Trial p G M Unit)) :
    μ.toOuterMeasure {t | inconsistent p t.secret t.coins (ddhCheck (q := q) g) g t.decrypt t.attempt}=0 := by
  sorry
