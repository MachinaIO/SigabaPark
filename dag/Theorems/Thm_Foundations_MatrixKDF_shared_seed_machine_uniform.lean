import Definitions.Def_Foundations_LeftoverHash_Product
import Definitions.Def_Foundations_Impl_MatrixKDF

open SigabaNeo Foundations Cslib Cslib.Probability Foundations.MatrixKDF
open scoped Cslib.Probability.PMF ENNReal

theorem Foundations.MatrixKDF.shared_seed_machine_uniform (s n m t : ℕ) (Y : Finset (List Bool)) (hne : Y.Nonempty)
    (hlen : ∀ y ∈ Y, y.length = n) (sources : Fin t → PMF Y) (γ : ℝ)
    (hγ : ∀ i x, (sources i x).toReal ≤ γ) :
    let p := params s n m Y hne
    let E := evaluator s n m Y hne hlen
    t * KDF.cost (LeftoverKDF.impl E) ≤ t * bound (KDF.paramsWord p).length n m ∧
    dist (LeftoverHash.joint (p := p) (fun k i => LeftoverHash.hashed E k (sources i)))
      (LeftoverHash.joint (p := p) (m := t) (fun _ _ => Probability.PMF.uniformOfFintype _)) ≤
      t * (Real.sqrt ((2:ℝ)^m * γ) / 2) := by sorry
