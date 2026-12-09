import Definitions.Def_Foundations_Commitment
import CslibFrontier.Probability.PMF.Event

open Foundations SigabaNeo Cslib.Probability.PMF

theorem solution (p : Commitment.Params) (impl : Impl Commitment.sig)
    (pp c o₀ o₁ : List Bool) (h₀ : Commitment.IsMsg p [false]) (h₁ : Commitment.IsMsg p [true]) :
    let v₀ := Commitment.verify p impl pp [false] c o₀
    let v₁ := Commitment.verify p impl pp [true] c o₁
    let force := ((v₀ true).toReal + (v₁ true).toReal)/2
    2*(force-1/2) ≤ (Commitment.isDoubleOpening p impl pp c [false] o₀ [true] o₁ true).toReal := by
  intro v₀ v₁ force
  have hd : ([false] : List Bool) ≠ [true] := by decide
  simp only [Commitment.isDoubleOpening, h₀,h₁,hd, and_self,if_true]
  change 2*(force-1/2) ≤ ((v₀.bind fun a => v₁.map fun b => a && b) true).toReal
  have eq : (v₀.bind fun a => v₁.map fun b => a && b) true = v₀ true * v₁ true := by
    simp [PMF.bind_apply,PMF.map_apply,tsum_bool]
  rw [eq,ENNReal.toReal_mul]
  have h (v : PMF Bool) : (v true).toReal ≤ 1 := by
    have := ENNReal.toReal_mono (by simp) (v.coe_le_one true)
    simpa using this
  dsimp only [force]
  nlinarith [mul_nonneg (sub_nonneg.mpr (h v₀)) (sub_nonneg.mpr (h v₁))]
