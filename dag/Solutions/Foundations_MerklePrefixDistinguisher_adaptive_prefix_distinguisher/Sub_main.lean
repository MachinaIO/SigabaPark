import Definitions.Def_Foundations_MerklePrefixDistinguisher

open Foundations Foundations.MerklePrefixDistinguisher SigabaNeo Foundations.MerklePrefixOracle

theorem solution (w d l : ℕ) (h : W → W) (A : Machine 1) (x : W) :
    (machine w d l A).runWith (PRF.evalOracle (d*w+1) (fun z => PMF.pure (h z))) x () =
      A.runWith (client w d l h) x () := by
  exact Foundations.MerklePrefixDistinguisher.execution w d l h A x
