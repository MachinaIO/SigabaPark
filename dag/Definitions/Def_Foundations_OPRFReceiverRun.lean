import Definitions.Def_Foundations_OPRFReceiverAssembly

/-! # Three-channel execution law for the OPRF receiver
The two modular samples come from independent blocks of fair coins. All three
host handlers may be stateful. The last digest is returned with the final host
state, including when the sender chooses its admitted response maliciously. -/
namespace Foundations.OPRFReceiverRun
open SigabaNeo Cslib SigabaNeo.Lattices.Algo OPRFReceiverAssembly OPRFRegisterPower
open ThresholdGSPrivatePorts (respond)
variable {S : Type}

noncomputable def ports (p w : ℕ) (h send : W → StateT S PMF (Fin p)) (last : W → StateT S PMF W)
    (o : Fin 3 × W) (s : S) : PMF (W × S) :=
  if o.1=2 then last o.2 s else ((if o.1=0 then h else send) o.2 s).map fun z => (num w z.1.val,z.2)

noncomputable def protocol (w p q g u bits : ℕ) (x : W)
    (h send : W → StateT S PMF (Fin p)) (last : W → StateT S PMF W) (s : S) :=
  (BitString.uniformList bits).bind fun a => (BitString.uniformList bits).bind fun b =>
    let r := val a%(q-1)+1
    let t := val b%q
    (h x s).bind fun y => (send (num w ((y.1.val^r%p)*g^t%p)) y.2).bind fun z =>
      last (encodeTuple [x,num w ((z.1.val*(u^(q-1)%p)^t%p)^(r^(q-2)%q)%p)]) z.2

theorem run (k w p q g u bits L : ℕ) (x : W) (hx : x.length=k) (room : 2*p≤2^w)
    (hq : 1<q) (qp : q≤p) (hg : g<p) (hu : u<p) (h send : W → StateT S PMF (Fin p))
    (last : W → StateT S PMF W) (s : S) (cap : ∀ b st,∀ z ∈ (last b st).support,z.1.length≤L) :
    (machine k w p q g u bits L).runWith (ports p w h send last) x s =
      protocol w p q g u bits x h send last s := by
  let P := processors k w p q g u
  let O := ports p w h send last
  let F := fun z : Fin 2 × W => O (z.1.castSucc,z.2)
  rw [OPRFReceiverAssembly.machine,OutQ.runWith_outQuery _ _ O _ _ (ThresholdOracleClock.halts _ _ _ _) cap,
    ThresholdOracleClock.law,ThresholdGSPrivateMachine.run _ _ _ _ _ F _ hx,
    OPRFReceiverSetup.initial k w q bits hq (by omega) x hx]
  simp only [OPRFReceiverSetup.law,protocol,PMF.bind_bind,PMF.bind_map,Function.comp_def]
  apply congrArg (PMF.bind _);funext a
  apply congrArg (PMF.bind _);funext b
  let r := val a%(q-1)+1
  let t := val b%q
  have hr : r<q := by have := Nat.mod_lt (val a) (show 0<q-1 by omega);dsimp [r];omega
  have ht : t<2^w := (Nat.mod_lt _ (by omega : 0<q)).trans_le (by omega)
  change ((driver k w P).runWith (respond P w F (saved w r t x)) (saved w r t x) s).bind _=_
  rw [driver_run k w r t P F x hx]
  simp only [PMF.bind_bind,respond,F,O,ports,Fin.castSucc_zero,Fin.isValue,ite_true,
    show (0:Fin 3)≠2 by decide,show (1:Fin 2).castSucc≠2 by decide,show (1:Fin 2).castSucc≠0 by decide,
    ite_false,PMF.bind_map,Function.comp_def]
  apply congrArg (PMF.bind _);funext y
  have take (n : ℕ) : (num w n).take w=num w n := List.take_of_length_le (by simp [num])
  simp only [take]
  rw [show (P 0).run _=_ from blind_call k w p q g u y.1.val r t x hx room (by omega)
    y.1.isLt hg (by omega) ht,PMF.pure_bind]
  apply congrArg (PMF.bind _);funext z
  rw [show (P 1).run _=_ from final_call k w p q g u z.1.val r t x hx room (by omega)
    hq qp z.1.isLt hu hr ht,PMF.pure_bind]
  rfl

end Foundations.OPRFReceiverRun
