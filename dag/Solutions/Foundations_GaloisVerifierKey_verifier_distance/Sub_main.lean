import Definitions.Def_Foundations_GaloisVerifierKey

open Foundations SigabaNeo Cslib GaloisVariableTranscript GaloisLaneRisk GaloisShortLane GaloisLaneSecurity GaloisLaneCoupling GaloisVerifierKey GaloisPolynomial

theorem solution {t L : ℕ} (u : ℕ) (hw : t+u=128) (ask : Policy t L) (q B : ℕ)
    (admit : ∀ l∈(full ask (ideal t u hw) q []).support,
      (names l).Nodup ∧ (∀ v∈names l,ValidMixed B v) ∧ l.length≤q)
    (E : R → History t → Prop) :
    |prob (sampled u hw ask q) (fun z => E z.1 z.2.1)-prob (deferred u hw ask q) (fun z => E z.1 z.2.1)| ≤
      ((q+1).choose 2:ℝ)*rate B := by
  exact GaloisVerifierKey.compare u hw ask q B admit E
