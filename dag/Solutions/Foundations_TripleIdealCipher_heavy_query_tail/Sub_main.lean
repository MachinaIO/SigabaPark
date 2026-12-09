import Definitions.Def_Foundations_TripleIdealCipherHeavy

open Foundations Foundations.PermutationDomains Foundations.TripleIdealCipher
open Foundations.TripleIdealCipher.Heavy Cslib.Probability.PMF
open Foundations.TripleIdealCipher.Frozen

theorem solution {K X : Type} [Fintype K] [DecidableEq K] [Nonempty K] (ask : Ask (Option K) X) (p : Tables (Option K) X) (q h : ℕ)
    (hh : 0<h) :
    ((uniformOfFintype (Keys K)).toOuterMeasure
      {ks | h ≤ hits ks (publicOnly (log ask p q))}).toReal ≤
        3*(q:ℝ)/((h:ℝ)*Fintype.card K) := by
  exact Heavy.tail ask p q h hh
