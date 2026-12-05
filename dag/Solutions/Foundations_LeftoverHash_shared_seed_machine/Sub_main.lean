import Definitions.Def_Foundations_LeftoverHash_Product

open SigabaNeo Cslib Cslib.Probability Foundations
open scoped Cslib.Probability.PMF ENNReal

theorem solution (p : KDF.Params) (H : LeftoverKDF.Hash p) (E : LeftoverKDF.Evaluator p H)
    (m : ℕ) (sources : Fin m → PMF p.ySet) (γ α : ℝ) (ε : ℝ≥0∞)
    (hu : IsUniversalHash (Probability.PMF.uniformOfFintype p.xSet) H ε) (hε : ε ≠ ⊤)
    (hα : (2:ℝ)^p.zLen * ε.toReal ≤ 1+α)
    (hγ : ∀ i x, (sources i x).toReal ≤ γ) :
    m * KDF.cost (LeftoverKDF.impl E) = m * LeftoverKDF.cost E ∧
    dist (LeftoverHash.joint (p := p) (fun k i => LeftoverHash.hashed E k (sources i)))
        (LeftoverHash.joint (p := p) (m := m) (fun _ _ => Probability.PMF.uniformOfFintype _)) ≤
      m * (Real.sqrt ((2:ℝ)^p.zLen * γ + α) / 2) := ⟨congrArg (m * ·) (LeftoverKDF.cost_eq E), LeftoverHash.product_bound p H E m sources γ α ε hu hε hα hγ⟩
