import Definitions.Def_Foundations_GaloisUsedBlock

open Foundations SigabaNeo Cslib Probability.PMF GaloisUsedVerification GaloisVariableTranscript GaloisLaneSecurity GaloisLaneCoupling GaloisShortLane GaloisLaneRisk GaloisHashedIV
open GaloisPRFObserver (observed)
open GaloisUsedBlock

theorem solution {t L : ℕ} (u : ℕ) (hw : t+u=128) (ask : Policy t L) (send : History t → Try t)
    (Q B M s k : ℕ) (I : Impl BlockCipher.sig)
    (admit : ∀ l∈(full ask (ideal t u hw) Q []).support,
      (names l).Nodup ∧ (∀ v∈names l,ValidMixed B v) ∧ l.length≤Q) :
    let D := GaloisBlockIntegrity.keyed s k I
    let a := observer u hw ask send Q M
    let N := 1+Q*(L+2)
    a.IsQueryBounded N ∧ experiment u hw ask send Q M D ≤
      |observed D a-observed GaloisBlockIntegrity.permutations a|+(N.choose 2:ℝ)/2^128+
      ((Q+1).choose 2:ℝ)*rate B+((M+1:ℕ):ℝ)/2^t := by
  exact GaloisUsedBlock.integrity u hw ask send Q B M s k I admit
