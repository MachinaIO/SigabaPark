import Definitions.Def_Foundations_RSARevealTrialLaw

open Foundations Foundations.RSARevealTrialLaw SigabaNeo Foundations.RSARevealRange

variable {n : ℕ} [NeZero n]

theorem solution (l e T : ℕ) (hl : 0<l) (hn : 1<n) (hw : n<2^(2*l)) (hb : bound l<n)
    (hbound : n≤4*bound l) (u : (ZMod n)ˣ) (perm : Function.Bijective (image e u)) :
    (trials (RSABlinderTrial.machine (2*l) e (bound l))
      (RSABlinderTrial.input (2*l) n (u:ZMod n).val) T none).toReal=(3/4:ℝ)^T := by
  exact Foundations.RSARevealTrialLaw.timeout l e T hl hn hw hb hbound u perm
