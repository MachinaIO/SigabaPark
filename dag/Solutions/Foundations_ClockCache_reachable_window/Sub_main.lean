import Definitions.Def_Foundations_ClockCache

open Foundations SigabaNeo

theorem solution (F : ℕ → List Bool) (w t c : ℕ) (xs : List (ℕ × List Bool)) (v : List Bool)
    (times : ClockCache.Ordered 0 xs (ClockOTP.slot t)) (hv : v.length=w) (hf : ∀ j,(F j).length=w) :
    let h := ClockCache.run F c [] xs
    let a := TokenWindow.padded (4*c+1) (TokenWindow.kept t c h)
    let b := TokenWindow.padded (2*c+1) (TokenWindow.expected F t c)
    (TokenWindow.machine w (4*c+1) (2*c+1)).run (v ++ TokenWindow.cells w a ++ TokenWindow.cells w b)
      = PMF.pure [(ClockOTP.check F t c h v).1] := by
  exact ClockCache.scan_reachable F w t c xs v times hv hf
