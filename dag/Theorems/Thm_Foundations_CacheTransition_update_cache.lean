import Definitions.Def_Foundations_CacheTransition

open Foundations SigabaNeo

theorem Foundations.CacheTransition.update_cache (w m c r : ℕ) :
    (CacheTransition.machine w m c r).cost ≤ CacheTransition.bound w m c r ∧
    ∀ (t : ℕ) (F : ℕ → List Bool) (v : List Bool) (h : ClockOTP.History (List Bool)),
      ClockOTP.slot t < 2^w → v.length=m → h.length≤r → (∀ e∈h,e.2.length=m) →
      (∀ e∈h,e.1 ≤ ClockOTP.slot t) →
      (CacheTransition.machine w m c r).run ((ClockOTP.check F t c h v).1 ::
        (SigabaNeo.Lattices.Algo.toBits w (ClockOTP.slot t) ++ v ++ CacheTransition.records w h)) =
        PMF.pure (CacheTransition.records w (ClockOTP.check F t c h v).2) := by
  sorry
