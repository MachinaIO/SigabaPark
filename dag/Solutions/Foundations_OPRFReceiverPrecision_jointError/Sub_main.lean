import Definitions.Def_Foundations_OPRFReceiverPrecision

open Foundations Foundations.OPRFReceiverPrecision
open SigabaNeo SigabaNeo.Lattices.Algo Cslib Cslib.Probability.PMF OPRFReceiverAssembly OPRFReceiverRun
open OPRFRegisterPower (num)
variable {S B : Type} [Fintype B]

theorem solution (k w p q g u bits L : ℕ) [NeZero q] [NeZero (q-1)] (x : W) (hx : x.length=k)
    (room : 2*p≤2^w) (hq : 1<q) (qp : q≤p) (hg : g<p) (hu : u<p)
    (h send : W → StateT S PMF (Fin p)) (last : W → StateT S PMF W) (s : S) (see : W × S → B)
    (cap : ∀ b st,∀ z ∈ (last b st).support,z.1.length≤L) :
    dist (((machine k w p q g u bits L).runWith (ports p w h send last) x s).map see)
      ((uniformOfFintype (ZMod (q-1))).bind fun j => (uniformOfFintype (ZMod q)).bind
        (observed w p q g u x h send last s see j)) ≤
      ((2^bits%(q-1) : ℕ):ℝ)/2^bits + ((2^bits%q : ℕ):ℝ)/2^bits := by
  exact Foundations.OPRFReceiverPrecision.full k w p q g u bits L x hx room hq qp hg hu h send last s see cap
