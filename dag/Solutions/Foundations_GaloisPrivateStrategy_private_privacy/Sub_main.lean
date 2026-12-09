import Definitions.Def_Foundations_GaloisPrivateStrategy

open Foundations
open SigabaNeo Cslib Probability.PMF GaloisBlockQueries GaloisPRFObserver
open GaloisBlockIntegrity (permutations keyed)
open GaloisPrivateStrategy

theorem solution {S : Type} {L : ℕ} (coins : ProbComp S) (Q : ℕ) (ask : S → GaloisBlockPrivacy.Ask L)
    (test : S → GaloisBlockPrivacy.Test) (s k : ℕ) (I : Impl BlockCipher.sig) :
    let D := keyed s k I
    let a := fun b => mix coins (fun x => GaloisBlockPrivacy.observer (ask x) (test x) b Q [])
    let N := Q*(L+2)
    (∀ b, (a b).IsQueryBounded N) ∧
    |prob (lr coins Q ask test D true) (·=true)-prob (lr coins Q ask test D false) (·=true)| ≤
      |observed D (a true)-observed permutations (a true)| + 2*((N.choose 2 : ℝ)/2^128) +
      |observed D (a false)-observed permutations (a false)| := by
  exact GaloisPrivateStrategy.privacy coins Q ask test s k I
