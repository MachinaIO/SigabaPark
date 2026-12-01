import Definitions.Def_Foundations_OPRFReceiverRun

open Foundations Foundations.OPRFReceiverRun
open SigabaNeo Cslib SigabaNeo.Lattices.Algo OPRFReceiverAssembly OPRFRegisterPower
open ThresholdGSPrivatePorts (respond)
variable {S : Type}

theorem solution (k w p q g u bits L : ℕ) (x : W) (hx : x.length=k) (room : 2*p≤2^w)
    (hq : 1<q) (qp : q≤p) (hg : g<p) (hu : u<p) (h send : W → StateT S PMF (Fin p))
    (last : W → StateT S PMF W) (s : S) (cap : ∀ b st,∀ z ∈ (last b st).support,z.1.length≤L) :
    (machine k w p q g u bits L).runWith (ports p w h send last) x s =
      protocol w p q g u bits x h send last s := by
  exact Foundations.OPRFReceiverRun.run k w p q g u bits L x hx room hq qp hg hu h send last s cap
