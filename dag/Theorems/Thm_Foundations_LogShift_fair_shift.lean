import Definitions.Def_Foundations_LogShift

open SigabaNeo Foundations Foundations.LogShift

theorem Foundations.LogShift.fair_shift (T : ℕ) (G : DLog.GroupDesc) [NeZero G.q] (hG : Function.Injective (elt G))
    (A : Machine) (a : ZMod G.q) :
    (∀ z ∈ (run G A a (shifts T G.q)).support, z = none ∨ z = some a) ∧
    |prob ((run G A a (shifts T G.q)).map (fun r => decide (r = some a))) (· = true) -
      prob (reference G A) (· = true)| ≤ (G.q : ℝ)/2^T := by
  sorry
