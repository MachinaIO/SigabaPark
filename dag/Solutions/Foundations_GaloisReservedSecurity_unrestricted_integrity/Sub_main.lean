import Definitions.Def_Foundations_GaloisReservedSecurity

open Foundations
open SigabaNeo Cslib Probability.PMF GaloisBlockQueries GaloisPolynomial GaloisConcreteField
open GaloisVariableTranscript GaloisLaneRisk GaloisShortLane GaloisUsedVerification
open GaloisLaneCoupling GaloisLaneSecurity
open GaloisPRFObserver (Program run observed)
open GaloisLengths
open GaloisUsedBlock (experiment observer plays result faithful_check)
open GaloisReservedFlags (sampled deferred Data)
open GaloisHashedIV GaloisTerminalProbe
open GaloisMixedIntegrity (joint wins reduction)
open Foundations.GaloisReservedSecurity

theorem solution {t L : ℕ} (u : ℕ) (hw : t+u=128) (ask : Policy t L) (send : History t → Try t)
    (fill : History t → NonceBytes) (Q B M s k : ℕ) (I : Impl BlockCipher.sig) (pos : 1≤M)
    (admit : ∀ l∈(full (augment Q ask send fill) (ideal t u hw) (Q+1) []).support,
      (names l).Nodup ∧ (∀ v∈names l,GaloisReservedRisk.Valid B v) ∧ l.length≤Q+1) :
    let D := GaloisBlockIntegrity.keyed s k I
    let a := GaloisUsedBlock.observer u hw (augment Q ask send fill) (fun l => send l.tail) (Q+1) M
    let N := 1+(Q+1)*(L+2)
    a.IsQueryBounded N ∧ prob (joint u hw ask Q D) (wins u hw M send) ≤
      |observed D a-observed GaloisBlockIntegrity.permutations a|+(N.choose 2:ℝ)/2^128+
      ((Q+2).choose 2:ℝ)*rate B+((M+1:ℕ):ℝ)/2^t := by
  exact GaloisReservedSecurity.integrity u hw ask send fill Q B M s k I pos admit
