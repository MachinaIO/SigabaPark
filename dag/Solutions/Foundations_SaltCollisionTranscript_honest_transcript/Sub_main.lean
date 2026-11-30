import Definitions.Def_Foundations_SaltCollisionTranscript

open Foundations Foundations.SaltCollisionTranscript SigabaNeo SaltedTargetRelay SaltCollisionDriver

theorem solution (g : Setup) (H : W → W → W) (eval : Evaluates g H) (A : Machine 1) (j : ℕ)
    (ht : A.time≤g.T) (hj : j<g.slots) (x : W) :
    (machine g A j).runWith (TCRHash.tcrOracle g.p) x none =
      (A.runWith (honest g.p (sign g H)) x []).map (fun z => (z.1,z.2[j]?)) := by
  exact Foundations.SaltCollisionTranscript.run g H eval A j ht hj x
