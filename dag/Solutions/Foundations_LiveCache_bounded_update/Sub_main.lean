import Definitions.Def_Foundations_LiveCache

open Foundations SigabaNeo

theorem solution (F : ℕ → LiveCache.Word) (w m c t : ℕ) (xs : List (ℕ × LiveCache.Word)) (v : LiveCache.Word)
    (clock : ClockCache.Ordered 0 xs (ClockOTP.slot t)) (fits : ClockOTP.slot t<2^w)
    (width : ∀ j,(F j).length=m) (hv : v.length=m) :
    let h := ClockCache.run F c [] xs
    (CacheTransition.machine w m c (4*c+1)).run ((ClockOTP.check F t c h v).1 ::
      (SigabaNeo.Lattices.Algo.toBits w (ClockOTP.slot t) ++ v ++ CacheTransition.records w h)) =
      PMF.pure (CacheTransition.records w (ClockOTP.check F t c h v).2) := by
  exact LiveCache.reachable F w m c t xs v clock fits width hv
