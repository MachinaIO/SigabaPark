import Definitions.Def_Foundations_ClockDecision

open Foundations SigabaNeo

theorem Foundations.ClockDecision.check_and_record (w m n r i : ℕ) (v : List Bool) (h : ClockOTP.History (List Bool)) (ys : List (List Bool))
    (cap : h.length≤r) (yl : ys.length=n) (hv : v.length=m)
    (hw : ∀ e∈h,e.2.length=m) (yw : ∀ y∈ys,y.length=m) :
    (ClockDecision.machine w m n r).cost ≤ ClockDecision.bound w m n r ∧
    (ClockDecision.machine w m n r).run (Turing.MultiTapeTM.frame (CacheTransition.records w h) ++ ys.flatten ++ SigabaNeo.Lattices.Algo.toBits w i ++ v) =
      PMF.pure ((ClockDecision.update i v h ys).1 :: CacheTransition.records w (ClockDecision.update i v h ys).2) := by
  sorry
