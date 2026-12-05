import Definitions.Def_Foundations_Cipher

/-!
# Guessing a hidden bit in the semantic-security game

Boneh–Shoup v0.6, Attack Game 2.4 and Theorem 2.10, pp. 25–26.
An adversary's output word is interpreted exactly as in `outputsOne`.
The guessing experiment runs the existing left/right experiment with a fair
hidden bit. The relation between advantages is exact for every machine.
-/

namespace Foundations.SemanticGuess

open Cslib SigabaNeo
open scoped ENNReal

noncomputable def outputBit {σ : Type} (r : PMF (List Bool × σ)) : PMF Bool :=
  r.map fun x => decide (x.1 = [true])

theorem output_probability {σ : Type} (r : PMF (List Bool × σ)) :
    ((outputBit r) true).toReal = outputsOne r := by
  unfold outputsOne prob
  rw [← PMF.toOuterMeasure_apply_singleton, outputBit, PMF.toOuterMeasure_map_apply]
  congr 2
  ext x
  simp

/-- The output records whether the guess equals the independently chosen hidden bit. -/
noncomputable def experiment (game : Bool → PMF Bool) : PMF Bool :=
  (Probability.PMF.uniformOfFintype Bool).bind fun b => (game b).map fun guess => decide (guess = b)

theorem advantage (game : Bool → PMF Bool) :
    |(game false true).toReal - (game true true).toReal| =
      2 * |((experiment game) true).toReal - 1/2| := by
  have hs (b : Bool) : (game b false).toReal + (game b true).toReal = 1 := by
    rw [← ENNReal.toReal_add ((game b).apply_ne_top _) ((game b).apply_ne_top _)]
    have h := (game b).tsum_coe
    rw [tsum_fintype, Fintype.sum_bool] at h
    rw [add_comm, h, ENNReal.toReal_one]
  have he : experiment game true =
      (2 : ℝ≥0∞)⁻¹ * game true true + (2 : ℝ≥0∞)⁻¹ * game false false := by
    simp [experiment, PMF.bind_apply, PMF.map_apply, tsum_fintype]
  rw [he, ENNReal.toReal_add (ENNReal.mul_ne_top (by norm_num) ((game true).apply_ne_top _))
    (ENNReal.mul_ne_top (by norm_num) ((game false).apply_ne_top _))]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  nth_rw 1 [← abs_of_nonneg (show (0:ℝ) ≤ 2 by norm_num)]
  rw [← abs_mul]
  apply (abs_sub_comm _ _).trans
  congr 1
  linarith [hs false]

end Foundations.SemanticGuess
