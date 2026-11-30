import Definitions.Def_Foundations_ThresholdElGamalInterpolationTape

open SigabaNeo Cslib SigabaNeo.Lattices.Algo Foundations.ThresholdPowerProductTape Foundations.ThresholdElGamalFull Foundations.ThresholdElGamalInterpolationTape

theorem Foundations.ThresholdElGamalInterpolationTape.group_interpolation_uniform  :
    ∃ K : ℕ, ∀ {p q m : ℕ} [NeZero p] [Fact q.Prime] {I : Type} [Fintype I] [DecidableEq I]
      (w b : ℕ) (e : Fin m ≃ I) (x : I → ZMod q) (y : ZMod q),
      (interpolate p w b e x y).cost ≤ K*(m*w+(2*w+3+(m*(2*w+b+5)+1))+10)^5 ∧
      (1<p → 2*p≤2^w → q≤2^b → ∀ v : I → (ZMod p)ˣ,
        (interpolate p w b e x y).run (words w (bases m (v ∘ e))) =
          PMF.pure (toBits w ((interpolateGroup x y v : (ZMod p)ˣ) : ZMod p).val)) := by
  sorry
