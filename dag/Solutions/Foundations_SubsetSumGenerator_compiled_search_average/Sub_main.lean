import Definitions.Def_Foundations_SubsetSumCompiled

open Foundations SigabaNeo Cslib Cslib.Probability.PMF Foundations.SubsetSumProjection Foundations.SubsetSumDecoder Foundations.SubsetSumDyadic Foundations.SubsetSumUnits Foundations.SubsetSumCompiled
open scoped BigOperators

theorem solution {n q : ℕ} [NeZero q] (hq : SmallUnits n q) (w : ℕ) (hw : 2*q≤2^w) (A : Machine) (δ : ℝ) (hδ : 0<δ)
    (k t : ℕ) (hk : 0<k) (hs : (n:ℝ) ≤ 2*(δ/2)^2*(2^k-1 : ℕ)) :
    let real := (uniformOfFintype (BitString n)).bind (planted (q := q))
    let ideal := uniformOfFintype (Instance n q)
    (|A.acceptProb (real.map (enc w))-A.acceptProb (ideal.map (enc w))|/(2*(n+1))-δ)/8 - bias n q t ≤
      𝔼 a : Weights n q, (trial w A k t a true).toReal := by
  exact SubsetSumCompiled.reduction hq w hw A δ hδ k t hk hs
