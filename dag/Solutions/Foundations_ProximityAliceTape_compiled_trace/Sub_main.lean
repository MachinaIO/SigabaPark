import Definitions.Def_Foundations_ProximityAliceTape

open Foundations SigabaNeo Cslib Foundations.ProximityAliceTape Foundations.ProximityAffineTape

theorem solution {P t : ℕ} [Fact P.Prime] (Q : PRG.Params) (w h : ℕ) (a b r : Fin t → ZMod P)
    (hw : 2*P ≤ 2^w) (hQ : Q.outLen=h*(2*t)) (z : List Bool) (hz : z.length=Q.outLen) :
    let M := machine Q w h (2*t) (rows a b r)
    M.cost ≤ budget Q w h (2*t) (5*t) ∧ M.run (PRG.challengeWord Q z) =
      PMF.pure (fields w a b r (LinearSigma.unpack P h (2*t) z)) := by
  exact ProximityAliceTape.native Q w h a b r hw hQ z hz
