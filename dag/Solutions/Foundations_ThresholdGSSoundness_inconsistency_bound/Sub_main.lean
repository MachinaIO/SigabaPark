import Definitions.Def_Foundations_ThresholdGSSoundness

open Foundations.ThresholdGSSoundness Foundations.ThresholdElGamalFull Cslib.Crypto.Protocols.SecretSharing

theorem solution {q N : ℕ} [Fact q.Prime] {G M P : Type} [CommGroup G] [DecidableEq G]
    (p : Shamir.Params (ZMod q) (Fin N)) (verify : G → G → G → P → Bool)
    (g : G) (hg : Function.Injective (power (q := q) g)) (order : ∀ v : G, v^q=1) (μ : PMF (Trial p G M P)) :
    μ.toOuterMeasure {t | inconsistent p t.secret t.coins verify g t.decrypt t.attempt} ≤
      μ.toOuterMeasure {t | falseProof (q := q) verify g t.attempt.base
        (extract p t.secret t.coins verify g t.attempt)} := by
  exact soundness_bound p verify g hg order μ
