import Definitions.Def_Foundations_TESLATimed

open Foundations Foundations.TESLATimed Cslib
variable {K M T State : Type}

theorem Foundations.TESLATimed.timed_spoof_bound (f : K → K) (verify : K → M → T → Bool) (slot index : ℕ)
    (seed : PMF K) (sign : K → M → ProbComp T) (A : Adversary K M T State) :
    let keys := seed.map (f^[index])
    ((keys.bind fun k => (play f sign A k).eval.map (spoof f verify slot k)) true) ≤
      (keys.bind fun k => mac f verify slot sign A k) true +
      (keys.bind fun k => (substitute f sign A k).map (second f k)) true := by
  sorry
