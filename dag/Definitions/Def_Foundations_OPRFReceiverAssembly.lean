import Definitions.Def_Foundations_OPRFReceiverSetup
import Definitions.Def_Foundations_ThresholdGSPrivateCost

/-! # A single three-channel OPRF2 receiver tape (§11.6.3)
The initialization phase runs once. The two local processors read the same
private nonce and input from the forwarding machine's retained tape. Only
H₁(x), the blinded sender request, and the final H₂ packet leave the machine. -/
namespace Foundations.OPRFReceiverAssembly
open SigabaNeo Cslib ShamirRoot RSAHashStages RSAHashWires OPRFRegisterPower OPRFReceiverArithmetic
open ThresholdGSPrivatePorts (respond)
abbrev W := List Bool

def nonceArg (w c : ℕ) := tuple [.reg 0,lit w c,.take w (.drop w (.reg 1)),.take w (.reg 1)]
noncomputable def processors (k w p q g u : ℕ) : Fin 2 → Machine :=
  ![(seq (route [w,2*w+k] (nonceArg w g)) (blind w p)).M,
    (seq (save [w,2*w+k] (nonceArg w u) (unblind w p q))
      (route [w,w,2*w+k] (tuple [.drop (2*w) (.reg 2),.reg 0]))).M]
noncomputable def pickup (k w : ℕ) := routeN (2*w+k) [] (.drop (2*w) .input)
def saved (w r t : ℕ) (x : W) := num w t ++ (num w r ++ x)

private theorem fields (w r t : ℕ) (x : W) :
    (saved w r t x).take w=num w t ∧ ((saved w r t x).drop w).take w=num w r ∧
    (saved w r t x).drop (2*w)=x := by
  have ht : (num w t).length=w := by simp [num]
  have hr : (num w r).length=w := by simp [num]
  have tk (a b : W) (ha : a.length=w) : (a++b).take w=a := by rw [←ha,List.take_left]
  have dr (a b : W) (ha : a.length=w) : (a++b).drop w=b := by rw [←ha,List.drop_left]
  unfold saved
  rw [tk _ _ ht,dr _ _ ht,tk _ _ hr,show 2*w=w+w by omega,←List.drop_drop,dr _ _ ht,dr _ _ hr]
  exact ⟨rfl,rfl,rfl⟩

theorem pickup_run (k w r t : ℕ) (x : W) (hx : x.length=k) :
    (pickup k w).M.run (saved w r t x)=PMF.pure x := by
  rw [pickup,routeN,routing _ _ _ _ (by simp [saved,num,hx];omega)]
  simp [eval,(fields w r t x).2.2]

private theorem arg (w c a r t : ℕ) (x : W) :
    eval id (encodeTuple [num w a,saved w r t x]) [num w a,saved w r t x] (nonceArg w c) =
      packet w a c r t := by simp [nonceArg,packet,lit,eval,(fields w r t x).1,(fields w r t x).2.1]

theorem blind_call (k w p q g u a r t : ℕ) (x : W) (hx : x.length=k) (room : 2*p≤2^w)
    (hp : 1<p) (ha : a<p) (hg : g<p) (hr : r<2^w) (ht : t<2^w) :
    (processors k w p q g u 0).run (encodeTuple [num w a,saved w r t x]) =
      PMF.pure (num w ((a^r%p)*g^t%p)) := by
  change (seq _ _).M.run _=_
  rw [followed _ _ _ _ (route_run _ _ _ (by simp [num,saved,hx];omega)),arg]
  exact blind_run _ _ _ _ _ _ room hp ha hg hr ht

theorem final_call (k w p q g u z r t : ℕ) (x : W) (hx : x.length=k) (room : 2*p≤2^w)
    (hp : 1<p) (hq : 1<q) (qp : q≤p) (hz : z<p) (hu : u<p) (hr : r<q) (ht : t<2^w) :
    (processors k w p q g u 1).run (encodeTuple [num w z,saved w r t x]) =
      PMF.pure (encodeTuple [x,num w ((z*(u^(q-1)%p)^t%p)^(r^(q-2)%q)%p)]) := by
  let v := num w ((z*(u^(q-1)%p)^t%p)^(r^(q-2)%q)%p)
  have h := unblind_run w p q z u r t room hp hq qp hz hu hr ht
  change (seq _ _).M.run _=_
  rw [followed _ _ _ _ (save_run _ _ _ _ v (by simp [saved,num,hx];omega) (by rw [arg];exact h)),
    route_run _ _ [v,num w z,saved w r t x] (by simp [saved,num,hx,v];omega)]
  simp [eval,v,(fields w r t x).2.2]

noncomputable def driver (k w : ℕ) (P : Fin 2 → Machine) : Machine 2 :=
  OutQ.outQuery (ThresholdOracleClock.machine
    (OutQ.outQuery (ThresholdOracleClock.machine (pickup k w).M) (P 0).time)) (P 1).time

noncomputable def machine (k w p q g u bits L : ℕ) : Machine 3 :=
  let P := processors k w p q g u
  let I := (OPRFReceiverSetup.init k w q bits).M
  OutQ.outQuery (ThresholdOracleClock.machine
    (ThresholdGSPrivateMachine.machine I P (driver k w P) k w)) L

theorem driver_run {S : Type} (k w r t : ℕ) (P : Fin 2 → Machine)
    (O : Fin 2 × W → StateT S PMF W) (x : W) (hx : x.length=k) (s : S) :
    let v := saved w r t x
    (driver k w P).runWith (respond P w O v) v s =
      (respond P w O v (0,x) s).bind fun y => respond P w O v (1,y.1) y.2 := by
  intro v
  have lim (o : Fin 2) (b : W) (s' : S) (z : W × S) (hz : z ∈ (respond P w O v (o,b) s').support) :
      z.1.length≤(P o).time := by
    obtain ⟨a,_,hr⟩ := (PMF.mem_support_bind_iff ..).mp hz
    obtain ⟨y,hy,rfl⟩ := (PMF.mem_support_map_iff ..).mp hr
    exact MLoop.length_le_time_of_mem_run _ _ _ hy
  rw [driver,OutQ.runWith_outQuery _ _ _ _ _ (ThresholdOracleClock.halts _ _ _ _) (lim 1),
    ThresholdOracleClock.law,OutQ.runWith_outQuery _ _ _ _ _ (ThresholdOracleClock.halts _ _ _ _) (lim 0),
    ThresholdOracleClock.law,LamportR.runWith_closed,pickup_run k w r t x hx,PMF.pure_map,PMF.pure_bind]
  rfl

end Foundations.OPRFReceiverAssembly
