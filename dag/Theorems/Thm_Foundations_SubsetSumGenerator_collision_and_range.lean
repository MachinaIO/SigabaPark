import Definitions.Def_Foundations_Game
import CslibFrontier.Probability.BitString.SubsetSum
import CslibFrontier.Probability.PMF.Uniform

open Foundations Cslib Cslib.Probability.PMF

theorem Foundations.SubsetSumGenerator.collision_and_range (n q : ℕ) [NeZero q] (x y : Fin n → Bool) (h : x ≠ y) :
    let G := @BitString.SubsetSum.hash (Fin n) (ZMod q) _ _
    let weights := uniformOfFintype (Fin n → ZMod q)
    prob weights (fun a => G a x = G a y) = 1/q ∧
      ∀ a, prob (uniformOfFintype (ZMod q)) (fun t => ∃ s, G a s = t) ≤ 2^n/(q:ℝ) := by
  sorry
