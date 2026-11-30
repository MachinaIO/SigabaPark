import Definitions.Def_Foundations_BonehBoyen

open Foundations Foundations.BonehBoyen

theorem solution {F : Type} [Field F] (cs : List F) (a m r w h : F)
    (d : ℕ) (hr : evalPoly m cs ≠ r)
    (hv : w * (a-m) + r = evalPoly a cs) :
    let inv := (w - quotientEval a m cs) / (evalPoly m cs - r)
    inv * (h*a^(d+2) - h*m^(d+2)) - h*powerTail a m d = h*a^(d+1) := by
  dsimp only
  have hd : ∀ l : List F, evalPoly a l - evalPoly m l = (a-m)*quotientEval a m l := by
    intro l
    induction l with
    | nil => simp [evalPoly, quotientEval]
    | cons c l ih =>
      simp only [evalPoly, quotientEval]
      linear_combination a * ih
  have hi : (w - quotientEval a m cs) * (a-m) = evalPoly m cs - r := by
    linear_combination hv + hd cs
  have hp : a^(d+2) - m^(d+2) = (a-m)*(a^(d+1)+powerTail a m d) := by
    induction d with
    | zero => simp [powerTail]; ring
    | succ d ih =>
      simp only [powerTail, pow_succ] at ih ⊢
      linear_combination m * ih
  have hs : h*a^(d+2) - h*m^(d+2) = h*((a-m)*(a^(d+1)+powerTail a m d)) := by
    linear_combination h * hp
  rw [hs]
  field_simp [sub_ne_zero.mpr hr]
  linear_combination h * (a^(d+1)+powerTail a m d) * hi
