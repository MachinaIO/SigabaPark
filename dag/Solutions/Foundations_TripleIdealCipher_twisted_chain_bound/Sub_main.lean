import Definitions.Def_Foundations_TripleIdealCipherTwisted

open Foundations Foundations.PermutationDomains Foundations.TripleIdealCipher
open Foundations.TripleIdealCipher.Twisted Cslib.Probability.PMF
open Foundations.TripleIdealCipher.Frozen

theorem solution {K X : Type} [Fintype K] [DecidableEq K] [Nonempty K] [Fintype X] [DecidableEq X]
    [Nonempty X] (dummy : K) (S : Equiv.Perm X) (F G : X → X) (ask : Ask (Option K) X) (q : ℕ) :
    let k : ℝ := Fintype.card K
    let n : ℝ := Fintype.card X
    ((uniformOfFintype (Tables K X × Keys K)).toOuterMeasure
      {v | path F G v.2 (publicOnly (log ask (withStandard S v.1) q))}).toReal ≤
      153 * max (k/n) (Real.logb 2 n) * (q:ℝ)^2/k^3 + 1/k := by
  exact Twisted.fixed_standard dummy S F G ask q
