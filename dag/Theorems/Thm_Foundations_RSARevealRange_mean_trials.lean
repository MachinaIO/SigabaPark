import Definitions.Def_Foundations_RSARevealRange

open Foundations Foundations.RSARevealRange RSATDF
variable {n : ℕ} [NeZero n]

theorem Foundations.RSARevealRange.mean_trials (e b : ℕ) (u : (ZMod n)ˣ) (hi : Function.Bijective (image e u))
    (hb : b<n) (hq : n≤4*b) :
    (∑' t : ℕ, (tryLoop (trial e u) (interval b hb) t none).toReal) ≤ 4 := by
  sorry
