import Definitions.Def_Foundations_GaloisShortBlock

open Foundations
open Cslib SigabaNeo Probability.PMF GaloisPolynomial GaloisConcreteField GaloisConcreteEncoding GaloisBlockQueries GaloisLengths GaloisCounter GaloisNonceTranscript GaloisPrefixBound GaloisPRFObserver GaloisAdaptiveDomains
open Foundations.GaloisShortBlock

theorem solution {L : ℕ} (t u : ℕ) (hw : t+u=128) (B Q : ℕ) (ask : Ask L) (send : Send t)
    (s k : ℕ) (I : Impl BlockCipher.sig) :
    let a := observe t u hw B Q ask send
    let D := GaloisBlockIntegrity.keyed s k I
    let N := Q*(L+2)+2
    a.IsQueryBounded N ∧ prob (D.bind fun g => run g (raw B ask send Q []))
      (fun o => shortTest t u hw o=true) ≤
      |observed D a-observed GaloisBlockIntegrity.permutations a|+(N.choose 2 : ℝ)/2^128+((B+1:ℕ):ℝ)/2^t := by
  exact GaloisShortBlock.integrity t u hw B Q ask send s k I
