import Definitions.Def_Foundations_SubsetSumSearch

open Foundations SigabaNeo Cslib Cslib.Probability.PMF SubsetSumProjection SubsetSumDecoder SubsetSumSearch
open scoped BigOperators

theorem solution {n q : ℕ} [NeZero q] [Fact q.Prime] (hq : 2*n+1<q)
    (enc : Instance n q → List Bool) (A : Machine) (δ : ℝ) (hδ : 0<δ)
    (k : ℕ) (hk : 0<k) (hsize : (n:ℝ) ≤ 2*(δ/2)^2*(2^k-1 : ℕ)) :
    let real := (uniformOfFintype (BitString n)).bind (planted (q := q))
    let ideal := uniformOfFintype (Instance n q)
    ∃ D : BitString A.time → Instance n q → Bool,
      (∀ v, observe (uniformOfFintype (BitString A.time)) D v =
        (A.run (enc v)).map (fun w => decide (w=[true]))) ∧
      (|A.acceptProb (real.map enc)-A.acceptProb (ideal.map enc)|/(2*(n+1))-δ)/8 ≤
        𝔼 a : Weights n q, success (uniformOfFintype (BitString A.time)) D k a := by
  exact SubsetSumSearch.reduce hq enc A δ hδ k hk hsize
