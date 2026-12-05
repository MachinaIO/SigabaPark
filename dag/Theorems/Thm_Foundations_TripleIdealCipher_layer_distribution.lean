import Definitions.Def_Foundations_TripleIdealCipherLayers

open Foundations Foundations.PermutationDomains Foundations.TripleIdealCipher
open Foundations.TripleIdealCipher.Layers Cslib.Probability.PMF

theorem Foundations.TripleIdealCipher.layer_distribution  {X : Type} [Fintype X] [DecidableEq X] (S : Equiv.Perm X) :
    (uniformOfFintype (Three X)).map (enforce S) =
      (uniformOfFintype (Three X)).map (fromLayers S) := by
  sorry
