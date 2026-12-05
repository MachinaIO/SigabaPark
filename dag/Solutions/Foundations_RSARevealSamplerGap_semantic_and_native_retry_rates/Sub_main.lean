import Definitions.Def_Foundations_RSARevealSamplerGap

open Foundations Foundations.RSARevealSamplerGap SigabaNeo Foundations.RSARevealRange

theorem solution {n : ℕ} [NeZero n] (w e b T : ℕ) (hn : 1<n) (hw : n<2^w) (hb : b<n) (u : (ZMod n)ˣ)
    (perm : Function.Bijective (image e u)) :
    (RSARevealTableClock.draw e b T hb u none).toReal=(1-(b:ℝ)/n)^T ∧
    ((((RSARevealRetryMachine.machine w e b T).run (RSABlinderTrial.input w n (u:ZMod n).val)).map
      RSARevealRetryMachine.decode) none).toReal=(1-(b:ℝ)/(2:ℝ)^w)^T := by
  exact Foundations.RSARevealSamplerGap.clocks w e b T hn hw hb u perm
