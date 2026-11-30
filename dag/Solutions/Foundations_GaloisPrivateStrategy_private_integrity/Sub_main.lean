import Definitions.Def_Foundations_GaloisPrivateStrategy

open Foundations
open SigabaNeo Cslib Probability.PMF GaloisBlockQueries GaloisPRFObserver
open GaloisBlockIntegrity (permutations keyed)
open GaloisPrivateStrategy

theorem solution {S : Type} {L : ℕ} (coins : ProbComp S) (B Q : ℕ) (ask : S → Ask L) (send : S → Submit)
    (s k : ℕ) (I : Impl BlockCipher.sig) :
    let D := keyed s k I
    let a := mix coins (fun x => observer B (ask x) (send x) Q [])
    let N := Q*(L+2)+2
    a.IsQueryBounded N ∧ prob (ci coins B Q ask send D) (·=true) ≤
      |observed D a-observed permutations a|+(N.choose 2 : ℝ)/2^128+((B+1 : ℕ) : ℝ)/2^128 := by
  exact GaloisPrivateStrategy.integrity coins B Q ask send s k I
