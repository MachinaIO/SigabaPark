import Definitions.Def_Foundations_IBEClockedCollision

open Foundations Foundations.IBEClockedCollision
open SigabaNeo Cslib

theorem Foundations.IBEClockedCollision.birthday (t n : ℕ) :
    (((Probability.PMF.iid (uniformWord n) t).map List.ofFn).toOuterMeasure
      {v : List (List Bool) | ¬v.Nodup}).toReal ≤ ((t*(t-1) : ℕ) : ℝ)/(2*2^n) := by
  sorry
