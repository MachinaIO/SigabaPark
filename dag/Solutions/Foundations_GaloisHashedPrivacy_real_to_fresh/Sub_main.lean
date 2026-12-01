import Definitions.Def_Foundations_GaloisHashedPrivacy

open Foundations SigabaNeo Cslib Probability.PMF Foundations.GaloisVariableTranscript Foundations.GaloisLaneCoupling Foundations.GaloisLaneSecurity Foundations.GaloisLaneRisk Foundations.GaloisHashedPrivacy
open GaloisPRFObserver (observed)

theorem solution {t L : ℕ} (u : ℕ) (hw : t+u=128) (ask : Policy t L) (test : History t → Bool)
    (q B s k : ℕ) (I : Impl BlockCipher.sig)
    (valid : ∀ l∈(full ask (ideal t u hw) q []).support,
      (names l).Nodup ∧ (∀ v∈names l,Valid B v) ∧ l.length≤q) :
    let D := GaloisBlockIntegrity.keyed s k I
    let a := program u hw ask (fun l => pure (test l)) q []
    let N := q*(L+2)
    a.IsQueryBounded N ∧
      |success u hw ask (fun l => pure (test l)) q D-
        prob (full ask (ideal t u hw) q []) (fun z => test z=true)| ≤
      |observed D a-observed GaloisBlockIntegrity.permutations a|+
        (N.choose 2:ℝ)/2^128+((q+1).choose 2:ℝ)*rate B := by
  exact GaloisHashedPrivacy.privacy u hw ask test q B s k I valid
