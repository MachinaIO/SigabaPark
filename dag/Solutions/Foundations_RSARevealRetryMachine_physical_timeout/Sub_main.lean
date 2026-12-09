import Definitions.Def_Foundations_RSARevealRetryMachine

open Foundations Foundations.RSARevealRetryMachine SigabaNeo

theorem solution {n : ℕ} [NeZero n] (l e T : ℕ) (hl : 0<l) (hn : 1<n) (hw : n<2^(2*l))
    (hb : RSARevealRange.bound l<n) (hbound : n≤4*RSARevealRange.bound l) (u : (ZMod n)ˣ)
    (perm : Function.Bijective (RSARevealRange.image e u)) :
    (((machine (2*l) e (RSARevealRange.bound l) T).run
      (RSABlinderTrial.input (2*l) n (u:ZMod n).val)).map decode none).toReal=(3/4:ℝ)^T := by
  exact Foundations.RSARevealRetryMachine.timeout l e T hl hn hw hb hbound u perm
