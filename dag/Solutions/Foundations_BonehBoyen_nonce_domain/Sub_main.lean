import Definitions.Def_Foundations_BonehBoyen

open Foundations Foundations.BonehBoyen

theorem solution {F : Type} [Field F] (a b m : F) (hb : b ≠ 0) :
    Function.Bijective (fun r : F => a+r*b+m) ∧
    (∀ d : F, a+((d-a-m)/b)*b+m = d) ∧
    (∀ r : F, a+r*0+(-a) = 0) := by
  have right : ∀ d : F, a+((d-a-m)/b)*b+m = d := by
    intro d
    simp [hb]
    ring
  refine ⟨⟨?_,fun d => ⟨_,right d⟩⟩,right,by simp⟩
  intro x y h
  apply mul_right_cancel₀ hb
  linear_combination h
