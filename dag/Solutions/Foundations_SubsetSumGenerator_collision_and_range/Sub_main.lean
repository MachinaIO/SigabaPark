import Definitions.Def_Foundations_Game
import CslibFrontier.Probability.BitString.SubsetSum
import CslibFrontier.Probability.PMF.Uniform

open Foundations Cslib Cslib.Probability.PMF

theorem solution (n q : ℕ) [NeZero q] (x y : Fin n → Bool) (h : x ≠ y) :
    let G := @BitString.SubsetSum.hash (Fin n) (ZMod q) _ _
    let weights := uniformOfFintype (Fin n → ZMod q)
    prob weights (fun a => G a x = G a y) = 1/q ∧
      ∀ a, prob (uniformOfFintype (ZMod q)) (fun t => ∃ s, G a s = t) ≤ 2^n/(q:ℝ) := by
  classical
  dsimp only
  constructor
  · unfold prob
    rw [toOuterMeasure_toReal_eq_sum_ite]
    simpa [one_div,ZMod.card] using
      (BitString.SubsetSum.collision_probability (G := ZMod q) x y h)
  · intro a
    let f := BitString.SubsetSum.hash a
    let image := Finset.univ.image f
    have hi : (Finset.univ.filter (fun t => ∃ s, f s = t)) = image := by
      ext t
      simp [image]
    unfold prob
    rw [toOuterMeasure_uniformOfFintype_toReal,ZMod.card]
    change ((Finset.univ.filter (fun t => ∃ s, f s = t)).card : ℝ)/q ≤ _ 
    rw [hi]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast (show image.card ≤ 2^n from Finset.card_image_le.trans (by simp))
