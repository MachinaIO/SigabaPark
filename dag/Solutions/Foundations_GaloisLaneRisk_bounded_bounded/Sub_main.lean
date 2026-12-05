import Definitions.Def_Foundations_GaloisLaneRisk

open Foundations
open SigabaNeo Cslib Probability.PMF GaloisLengths GaloisPolynomial GaloisConcreteField GaloisHashedIV GaloisVariableTranscript GaloisLaneCoupling GaloisLaneSecurity GaloisIVDomains
open Foundations.GaloisLaneRisk

theorem solution {t L : ℕ} (u : ℕ) (hw : t+u=128) (ask : Policy t L) (q B : ℕ)
    (valid : ∀ l∈(full ask (ideal t u hw) q []).support,
      (names l).Nodup ∧ (∀ v∈names l,Valid B v) ∧ l.length≤q) :
    prob (independent u hw ask q) (fun z => z.2=false) ≤ ((q+1).choose 2:ℝ)*rate B := by
  exact GaloisLaneRisk.bounded u hw ask q B valid
