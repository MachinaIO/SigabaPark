import Definitions.Def_Foundations_BonehBoyen

open Foundations Foundations.BonehBoyen

theorem solution {F : Type} [Field F] (a b κ target j t ρ : F) (hj : j ≠ target) :
    Function.Bijective (fun u : F => u - b/(j-target)) ∧
    puncturedKey a b κ target j t =
      ibeKey a (κ-a*target) (a*b) j (t - b/(j-target)) ∧
    (puncturedKey a b κ target j t).1 * ρ -
      (puncturedKey a b κ target j t).2 * ((a*j + (κ-a*target))*ρ) = a*b*ρ := by
  have hkey : puncturedKey a b κ target j t =
      ibeKey a (κ-a*target) (a*b) j (t-b/(j-target)) := by
    apply Prod.ext
    · dsimp [puncturedKey, ibeKey]
      field_simp [sub_ne_zero.mpr hj]
      ring
    · rfl
  refine ⟨⟨fun x y h => by linear_combination h, fun y => ⟨y + b/(j-target), by simp⟩⟩, hkey, ?_⟩
  rw [hkey]
  dsimp [ibeKey]
  ring
