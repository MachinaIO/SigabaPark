import Definitions.Def_Foundations_RSARevealFairTape

open Foundations Foundations.RSARevealFairTape SigabaNeo Foundations.RSARevealRange

variable {n : ℕ} [NeZero n]

theorem Foundations.RSARevealFairTape.dyadic_timeout (l e T : ℕ) (hl : 0<l) (hb : bound l<n) (hn : n≤4*bound l) (u : (ZMod n)ˣ)
    (perm : Function.Bijective (image e u)) :
    (draw (2*l) e (bound l) T hb u none).toReal=(3/4:ℝ)^T := by
  sorry
