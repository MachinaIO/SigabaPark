import Definitions.Def_Foundations_SubsetSumDecoderExperiment

open SigabaNeo Cslib Cslib.Probability.PMF Foundations.SubsetSumProjection Foundations.SubsetSumDecoder Foundations.SubsetSumDyadic Foundations.SubsetSumUnits Foundations.SubsetSumSearch
open scoped BigOperators

theorem solution {n q : ℕ} [NeZero q] (hq : SmallUnits n q)
    (enc : Instance n q → List Bool) (A : Machine) (δ : ℝ) (hδ : 0<δ)
    (w k t : ℕ) (hw : 2*q≤2^w) (hk : 0<k) (hsize : (n:ℝ) ≤ 2*(δ/2)^2*(2^k-1 : ℕ)) :
    let real := (uniformOfFintype (BitString n)).bind (planted (q := q))
    let ideal := uniformOfFintype (Instance n q)
    ∃ D : BitString A.time → Instance n q → Bool,
      (∀ v, observe (uniformOfFintype (BitString A.time)) D v =
        (A.run (enc v)).map (fun w => decide (w=[true]))) ∧
      (|A.acceptProb (real.map enc)-A.acceptProb (ideal.map enc)|/(2*(n+1))-δ)/8 - bias n q t ≤
        𝔼 a : Weights n q, (Foundations.SubsetSumDecoderExperiment.run w k D (draw n q t (uniformOfFintype (BitString A.time))) a true).toReal := by
  simpa only [Foundations.SubsetSumDecoderExperiment.law w k hw] using
    Foundations.SubsetSumFiniteSearch.reduce hq enc A δ hδ k t hk hsize
