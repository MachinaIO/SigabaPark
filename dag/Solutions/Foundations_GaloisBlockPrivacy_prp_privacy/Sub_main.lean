import Definitions.Def_Foundations_GaloisBlockPrivacy

open Foundations
open Cslib SigabaNeo Probability.PMF GaloisLengths GaloisPolynomial GaloisConcreteEncoding GaloisConcreteField GaloisNonceTranscript GaloisBlockQueries GaloisTablePrivacy
open GaloisPRFObserver (Program lift run observed)
open GaloisBlockPrivacy

theorem solution (s k : ℕ) (I : Impl BlockCipher.sig) {L : ℕ} (ask : Ask L) (test : Test) (Q : ℕ) :
    let D := GaloisBlockIntegrity.keyed s k I
    let a := fun b => observer ask test b Q []
    let N := Q*(L+2)
    (∀ b, (a b).IsQueryBounded N) ∧
    |success D ask test true Q-success D ask test false Q| ≤
      |observed D (a true)-observed GaloisBlockIntegrity.permutations (a true)| +
      2*((N.choose 2 : ℝ)/2^128) +
      |observed D (a false)-observed GaloisBlockIntegrity.permutations (a false)| := by
  exact GaloisBlockPrivacy.privacy s k I ask test Q
