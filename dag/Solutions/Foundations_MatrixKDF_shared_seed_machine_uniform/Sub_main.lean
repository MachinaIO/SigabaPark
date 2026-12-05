import Definitions.Def_Foundations_LeftoverHash_Product
import Definitions.Def_Foundations_Impl_MatrixKDF

open SigabaNeo Foundations Cslib Cslib.Probability Foundations.MatrixKDF
open scoped Cslib.Probability.PMF ENNReal

theorem solution (s n m t : ℕ) (Y : Finset (List Bool)) (hne : Y.Nonempty)
    (hlen : ∀ y ∈ Y, y.length = n) (sources : Fin t → PMF Y) (γ : ℝ)
    (hγ : ∀ i x, (sources i x).toReal ≤ γ) :
    let p := params s n m Y hne
    let E := evaluator s n m Y hne hlen
    t * KDF.cost (LeftoverKDF.impl E) ≤ t * bound (KDF.paramsWord p).length n m ∧
    dist (LeftoverHash.joint (p := p) (fun k i => LeftoverHash.hashed E k (sources i)))
      (LeftoverHash.joint (p := p) (m := t) (fun _ _ => Probability.PMF.uniformOfFintype _)) ≤
      t * (Real.sqrt ((2:ℝ)^m * γ) / 2) := by
  dsimp only
  refine ⟨Nat.mul_le_mul_left t ((LeftoverKDF.cost_eq _).le.trans (cost_le ..)), ?_⟩
  have hu := universal s n m Y hne hlen
  have hc : Fintype.card (Fin m → Bool) = 2^m := by simp
  have h := LeftoverHash.product_bound _ _ (evaluator s n m Y hne hlen) t sources γ 0 _ hu
    (by simp [params]; exact Fintype.card_ne_zero)
    (by simp [params]; convert (show (2:ℝ)^m * ((2:ℝ)^m)⁻¹ ≤ 1 by simp) using 2
        <;> congr 1 <;> norm_cast <;> apply (Fintype.card_congr (Equiv.refl _)).trans hc) hγ
  simpa [params] using h
