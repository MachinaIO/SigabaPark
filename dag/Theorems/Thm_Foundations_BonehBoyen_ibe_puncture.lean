import Definitions.Def_Foundations_BonehBoyen

open Foundations Foundations.BonehBoyen

theorem Foundations.BonehBoyen.ibe_puncture {F : Type} [Field F] (a b κ target j t ρ : F) (hj : j ≠ target) :
    Function.Bijective (fun u : F => u - b/(j-target)) ∧
    puncturedKey a b κ target j t =
      ibeKey a (κ-a*target) (a*b) j (t - b/(j-target)) ∧
    (puncturedKey a b κ target j t).1 * ρ -
      (puncturedKey a b κ target j t).2 * ((a*j + (κ-a*target))*ρ) = a*b*ρ := by sorry
