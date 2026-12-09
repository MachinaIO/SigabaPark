import Definitions.Def_Foundations_TripleIdealCipherFrozen

open Foundations Foundations.PermutationDomains Foundations.TripleIdealCipher
open Foundations.TripleIdealCipher.Frozen Cslib.Probability.PMF

theorem Foundations.TripleIdealCipher.freeze_standard {K X : Type} [DecidableEq K] [Fintype K] [Nonempty K] [Fintype X] [DecidableEq X] (a b c : K)
    (ha : a ≠ c) (hb : b ≠ c) (ask : Ask (Option K) X) (q : ℕ)
    (test : List (Entry (Option K) X) → Prop) :
    real (a,b,c) ask q test =
    ((uniformOfFintype (Tables (Option K) X)).toOuterMeasure
      {p | test (log ask (conditioned a b c p) q)}).toReal := by
  sorry
