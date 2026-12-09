import Definitions.Def_Foundations_TokenWindow

open Foundations SigabaNeo

theorem solution (F : ℕ → (List Bool)) (w t c r : ℕ) (h : ClockOTP.History (List Bool)) (v : (List Bool))
    (hv : v.length=w) (hr : (TokenWindow.kept t c h).length ≤ r)
    (hl : ∀ z∈TokenWindow.kept t c h,z.length=w) (hf : ∀ j, (F j).length=w) :
    let old := TokenWindow.padded r (TokenWindow.kept t c h)
    let targets := TokenWindow.padded (2*c+1) (TokenWindow.expected F t c)
    (TokenWindow.machine w r (2*c+1)).run (v ++ TokenWindow.cells w old ++ TokenWindow.cells w targets) =
      PMF.pure [(ClockOTP.check F t c h v).1] := by
  exact TokenWindow.checked_window F w t c r h v hv hr hl hf
