import Definitions.Def_Foundations_OPRFReceiverPrecision

/-! # OPRF1 on the three-channel receiver
Choosing the group identity for both masking bases removes the additive mask
from the sender request and the final-hash packet. Marginalizing that private
draw gives the OPRF1 experiment with only the multiplicative blinder. -/
namespace Foundations.OPRFFirstReceiverRun
open SigabaNeo Cslib SigabaNeo.Lattices.Algo OPRFReceiverAssembly OPRFReceiverRun
open OPRFRegisterPower (num)
variable {S : Type}

noncomputable def transcript (w p q bits : ℕ) (x : W) (h send : W → StateT S PMF (Fin p))
    (last : W → StateT S PMF W) (s : S) :=
  (BitString.uniformList bits).bind fun a =>
    let r := val a%(q-1)+1
    (h x s).bind fun y => (send (num w (y.1.val^r%p)) y.2).bind fun z =>
      last (encodeTuple [x,num w (z.1.val^(r^(q-2)%q)%p)]) z.2

theorem receiver (k w p q bits L : ℕ) (x : W) (hx : x.length=k) (room : 2*p≤2^w)
    (hq : 1<q) (qp : q≤p) (h send : W → StateT S PMF (Fin p)) (last : W → StateT S PMF W)
    (s : S) (cap : ∀ b st,∀ z ∈ (last b st).support,z.1.length≤L) :
    (machine k w p q 1 1 bits L).runWith (ports p w h send last) x s =
      transcript w p q bits x h send last s := by
  have hp : 1<p := by omega
  rw [run k w p q 1 1 bits L x hx room hq qp hp hp h send last s cap]
  simp [protocol,transcript,Nat.mod_eq_of_lt hp,Nat.mod_eq_of_lt (Fin.isLt _)]

end Foundations.OPRFFirstReceiverRun
