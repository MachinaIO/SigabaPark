import Definitions.Def_Foundations_GaloisReservedRisk

open Foundations
open SigabaNeo Cslib Probability.PMF GaloisPolynomial GaloisConcreteField GaloisHashedIV GaloisIVDomains
open GaloisVariableTranscript
open GaloisLaneCoupling (locus hi zeroBits ideal)
open GaloisLaneSecurity (full Flagged good)
open GaloisLaneRisk (names rate hit_pair zero_locus joined_prob)
open GaloisReservedGame (lane)
open GaloisReservedFlags
open Foundations.GaloisReservedRisk

theorem solution {t L : ℕ} (u : ℕ) (hw : t+u=128) (ask : Policy t L) (q B : ℕ)
    (admit : ∀ l∈(full ask (ideal t u hw) q []).support,
      (names l).Nodup ∧ (∀ v∈names l,Valid B v) ∧ l.length≤q)
    (E : R → History t → Prop) :
    |prob (sampled u hw ask q) (fun z => E z.1 z.2.1)-prob (deferred u hw ask q) (fun z => E z.1 z.2.1)| ≤
      ((q+1).choose 2:ℝ)*rate B := by
  exact GaloisReservedRisk.compare u hw ask q B admit E
