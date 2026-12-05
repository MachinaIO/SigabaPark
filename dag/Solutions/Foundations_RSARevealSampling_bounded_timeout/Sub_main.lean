import Definitions.Def_Foundations_RSARevealSampling

open Foundations Foundations.RSARevealSampling Cslib.Probability.PMF RSATDF RSARevealRange RSARevealResidues
variable {n : ℕ} [NeZero n]

theorem solution (e b T : ℕ) (u : (Z n)ˣ) (hi : Function.Bijective (image e u)) (hb : b<n) (hq : n≤4*b) :
    (tryLoop (uniformOfFintype (Z n)) (eligible e u (interval b hb)) T none).toReal ≤ (3/4:ℝ)^T := by
  exact Foundations.RSARevealSampling.clock e b T u hi hb hq
