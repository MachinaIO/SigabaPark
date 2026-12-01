import Definitions.Def_Foundations_RSARevealSampledDriver

open Foundations Foundations.RSARevealSampledDriver SigabaNeo

theorem solution (A : Machine 1) (w e b T n y : ℕ) (ms : List Bool)
    (hn : 1<n) (hw : n<2^w) (hy : y<n) (hb : b<n) :
    (machine A w e b T ms).run (RSABlinderTrial.input w n y)=experiment A w e b T n y ms := by
  exact Foundations.RSARevealSampledDriver.execution A w e b T n y ms hn hw hy hb
