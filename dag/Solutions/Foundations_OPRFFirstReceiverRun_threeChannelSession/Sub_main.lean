import Definitions.Def_Foundations_OPRFFirstReceiverRun

open Foundations Foundations.OPRFFirstReceiverRun
open SigabaNeo Cslib SigabaNeo.Lattices.Algo OPRFReceiverAssembly OPRFReceiverRun
open OPRFRegisterPower (num)
variable {S : Type}

theorem solution (k w p q bits L : ℕ) (x : W) (hx : x.length=k) (room : 2*p≤2^w)
    (hq : 1<q) (qp : q≤p) (h send : W → StateT S PMF (Fin p)) (last : W → StateT S PMF W)
    (s : S) (cap : ∀ b st,∀ z ∈ (last b st).support,z.1.length≤L) :
    (machine k w p q 1 1 bits L).runWith (ports p w h send last) x s =
      transcript w p q bits x h send last s := by
  exact Foundations.OPRFFirstReceiverRun.receiver k w p q bits L x hx room hq qp h send last s cap
