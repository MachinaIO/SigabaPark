import Definitions.Def_Foundations_RSARevealAcceptedMass

open Foundations Foundations.RSARevealAcceptedMass SigabaNeo Cslib Foundations.RSARevealRange

theorem solution {n : ℕ} [NeZero n] (w e b T : ℕ) (hn : 1<n) (hw : n<2^w) (hb : b<n) (u : (ZMod n)ˣ)
    (perm : Function.Bijective (image e u)) (a : ZMod n) (ha : image e u a∈interval b hb) :
    let native:=((RSARevealRetryMachine.machine w e b T).run (RSABlinderTrial.input w n (u:ZMod n).val)).map RSARevealRetryMachine.decode
    let ideal:=RSARevealTableClock.draw e b T hb u
    (b:ℝ)*(native (some a.val)).toReal=1-(1-(b:ℝ)/(2:ℝ)^w)^T ∧
      (b:ℝ)*(ideal (some a)).toReal=1-(1-(b:ℝ)/n)^T := by
  exact Foundations.RSARevealAcceptedMass.slots w e b T hn hw hb u perm a ha
