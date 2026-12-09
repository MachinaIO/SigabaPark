import Definitions.Def_Foundations_RandomPrefixRisk

open Foundations
open SigabaNeo Cslib RandomPrefixGuard MeasureTheory
open Foundations.RandomPrefixRisk

theorem solution {M K X : Type} (μ : PMF K) (e : K → M → X) (r : X → X → Prop)
    (sym : Symmetric r) (ε : ℝ) (hn : 0 ≤ ε)
    (pair : ∀ x y, x ≠ y → prob μ (fun k => r (e k x) (e k y)) ≤ ε)
    (Q : ℕ) (D : PMF (List M)) (limit : ∀ xs ∈ D.support, xs.length ≤ Q) :
    prob (D.bind fun xs => μ.map fun k => @decide (Bad (fun x y => r (e k x) (e k y)) xs) (Classical.propDecidable _))
      (·=true) ≤ (Q.choose 2 : ℝ)*ε := by
  exact Foundations.RandomPrefixRisk.mixed μ e r sym ε hn pair Q D limit
