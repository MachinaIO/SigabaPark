import Definitions.Def_Foundations_FSPhysicalFork

open Foundations
open SigabaNeo Cslib ROM Probability FSChallengeSplice
open Foundations.FSPhysicalFork

theorem solution {r ℓ : ℕ} (M : Machine) (alg : Word → V r ℓ → Row r) (n : ℕ) (s : Word) (hs : s.length≤n) (ready : FSPhysicalFork.Ready M alg s) :
    (FSPhysicalFork.machine n r ℓ M).run (encodeTuple [s])=(Forking.fork (PMF.pure s) alg).map extracted := by
  apply FSPhysicalFork.law <;> assumption
