import Definitions.Def_Foundations_CMACOneBlockSecurity

/-! # Single-key complete-block CMAC forgery in terms of the underlying block function -/
namespace Foundations.CMACSeedMixture
open SigabaNeo Cslib Crypto Turing EncodedPRF PrefixCBCExpansion HashComposeMachineView
open CMACOneBlockSecurity (test tag trace)
open PRFMAC.TapeRed (machB redFactor)

theorem conversion {n : ℕ} (d : Block n → Block n) (D : PMF (Tree (Block n) (Block n))) (F : PMF (Block n → Block n)) :
    experiment (D.map (test d)) F=experiment D (F.map (tag d)) := by
  simp only [experiment,PMF.bind_map,PMF.map_comp,Function.comp_def,(trace d _ _).1]

theorem average {Z : Type} {n : ℕ} (d : Block n ≃ Block n) (μ : PMF Z) (t : Z → Tree (Block n) (Block n)) (Q : ℕ)
    (limit : ∀ z f,(transcript f (t z)).2.length ≤ Q) :
    let D := μ.map t
    let U := Probability.PMF.uniformOfFintype (Block n → Block n)
    |prob (experiment D (U.map (tag d))) (·=true) - prob (experiment D U) (·=true)| ≤ (Q:ℝ)/2^n := by
  classical
  let U := Probability.PMF.uniformOfFintype (Block n → Block n)
  let D := μ.map t
  have swap (F : PMF (Block n → Block n)) : experiment D F =
      μ.bind fun z => F.map fun f => (transcript f (t z)).1 := by
    unfold experiment D
    simp only [PMF.map_comp,←PMF.bind_pure_comp,PMF.bind_bind,PMF.pure_bind,Function.comp_def]
    exact PMF.bind_comm ..
  dsimp only
  rw [swap,swap,CarterWegman.prob_true,CarterWegman.prob_true]
  apply PRPSwitch.abs_bind_sub_le _ _ _ _ _ (by positivity)
  intro a
  have h := CMACSeedPoint.point d (t a) Q (limit a)
  dsimp only at h
  rw [CarterWegman.prob_true,CarterWegman.prob_true] at h
  rw [CMACOneBlockSecurity.distribution,PMF.map_bind]
  simpa only [PMF.map_comp,Function.comp_def] using h

end Foundations.CMACSeedMixture
