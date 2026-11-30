import Definitions.Def_Foundations_SealedTagBirthday

open Foundations
open SigabaNeo Cslib Probability.PMF RandomNonceCollision SealedTagHybrid
open Foundations.SealedTagBirthday

theorem Foundations.SealedTagBirthday.adaptive_birthday {v k : ℕ} (R : Reader v k) (A : Machine 1) (w : W)
    (test : W × List Seen → PMF Bool) :
    |(((table R A w).bind test) true).toReal -
      (((online (uniformOfFintype (Pair v k)) R A w).bind test) true).toReal| ≤
        (A.time.choose 2 : ℝ)/2^v := by
  sorry
