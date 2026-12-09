import Definitions.Def_Foundations_GaloisPrefixBound

open Foundations
open Cslib SigabaNeo Probability.PMF GaloisPolynomial GaloisConcreteField GaloisLengths GaloisConcreteEncoding GaloisHashedIV
open Foundations.GaloisPrefixBound

theorem Foundations.GaloisPrefixBound.truncated_alteration (t u : ℕ) (hw : t+u=128) (x y : Input) (hne : x≠y)
    (old : R) (tag : BitString t) :
    prob (uniformOfFintype R) (fun k => tagPrefix t u hw
      (digest block.toEmbedding lengthBlock.toEmbedding k y +
      (old-digest block.toEmbedding lengthBlock.toEmbedding k x))=tag) ≤
      ((max (blocks x) (blocks y)+1:ℕ):ℝ)/2^t := by
  sorry
