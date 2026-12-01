import Definitions.Def_Foundations_FSSharedClock
import Definitions.Def_Foundations_FSSharedDispatcher

/-! Compositional polynomial bounds for the native Fiat–Shamir stateful
driver, two-way branches and logged cache processors. -/
namespace Foundations.FSUniformPorts
open SigabaNeo SigabaNeo.Tape.Prog Cslib ROM SigmaProtocol
open ElGamalM GlueP GGMHM FSSharedRoutes FSSharedDispatcher
open MerkleBounds Cascade.PacketRoute Cascade.PacketChain Yao.PrepWriter ShamirRoot
variable {X : Type} {z : X → ℕ}
local notation "B" => Poly z
local macro "prices" : tactic => `(tactic| (with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul | apply Poly.pow))
abbrev Gate (measure : X → ℕ) (f : X → ℕ → Stage) := ∀ (v : X → ℕ),Poly measure v → Poly measure fun i => (f i (v i)).bound
theorem compose {f g : X → ℕ → Stage} (a : Gate z f) (b : Gate z g) :
    Gate z fun i n => chain (f i n) (g i) := by
  intro v hv
  exact ((MerkleBounds.const 500000).mul (a v hv)).mul (b _ (a v hv))
theorem closeG {f : X → ℕ → Stage} (a : Gate z f) : Gate z fun i n => closeView (f i n) := by
  apply compose a;intro v hv
  simp only [wrapOut,route,wrapOutExpr,tuple,field,cat,framed,slice,lit,List.length_cons,List.length_nil];prices
theorem assemble {f : X → Stage} (hf : B fun i => (f i).bound) :
    Gate z fun i n => first n (f i) := by
  intro v hv
  simp only [first,Carry.onFirstFactor];prices
theorem passed : Gate z fun i n => box (idM n) := by
  intro v hv
  apply Poly.of_le _ (fun i => cost_pM_le (.prim (.copy 41 0)) trivial (v i))
  simp only [pcount];prices
theorem branch {f g : X → ℕ → Stage} (a : Gate z f) (b : Gate z g) :
    Gate z fun i n => Cascade.PacketBranch.stage n (f i n) (g i n) := by
  intro v hv
  have af := a _ hv;have bg := b _ hv
  let z := fun i => 4*(v i+(f i (v i)).bound+(g i (v i)).bound+2)
  have h : B z := (MerkleBounds.const 4).mul (((hv.add af).add bg).add (MerkleBounds.const 2))
  have left := assemble af z h
  have right := assemble bg z h
  have sw : B fun i => (route (z i) [1,2,3] (Cascade.PacketBranch.swap (z i))).bound := by
    simp only [Cascade.PacketBranch.swap,route,tuple,field,cat,blank,framed,slice,lit,List.length_cons,List.length_nil];prices
  have pk : B fun i => (route (z i) [1,2,3] (Cascade.PacketBranch.pick (z i))).bound := by
    simp only [Cascade.PacketBranch.pick,route,tuple,field,cat,blank,framed,slice,lit,List.length_cons,List.length_nil];prices
  exact ((MerkleBounds.const 500000).mul left).mul (((MerkleBounds.const 500000).mul sw).mul (((MerkleBounds.const 500000).mul right).mul pk))
theorem publicGate {params : X → ROM.Params} {slots : X → ℕ} (t : B slots) (x : B fun i => (params i).maxInput) (l : B fun i => (params i).outLen) : Gate z fun i n => publicPort (params i) (slots i) n := by
  apply compose
  · intro v hv;simp only [hashArg,route,hashArgExpr,tuple,field,cat,framed,slice,lit,List.length_cons,List.length_nil];prices
  apply closeG
  intro v hv
  let u := fun i => v i+(params i).outLen
  have hu : B u := hv.add l
  have hmid : B fun i => (FSLoggedHashPort.mid (params i) (slots i) (u i)).bound := by
    simp only [FSLoggedHashPort.mid,first,FSLoggedHashPort.cache,FSCacheTape.bound,Carry.onFirstFactor,FSLoggedHashPort.bytes];prices
  have pr : B fun i => (FSLoggedHashPort.prep true (params i).maxInput (u i)).bound := by
    simp only [FSLoggedHashPort.prep,FSLoggedHashPort.layout,route,ite_true,tuple,field,cat,framed,slice,lit,List.length_cons,List.length_nil];prices
  have last : B fun i => (FSLoggedHashPort.finish (FSLoggedHashPort.mid (params i) (slots i) (u i)).bound).bound := by
    simp only [FSLoggedHashPort.finish,FSLoggedHashPort.finishExpr,route,blank,tuple,field,cat,framed,slice,lit,List.length_cons,List.length_nil];prices
  exact ((MerkleBounds.const 500000).mul pr).mul (((MerkleBounds.const 500000).mul hmid).mul last)
theorem normalized {J : X → Machine} (a : B fun i => (J i).cost) :
    B fun i => (OPRFOneMorePairResult.machine (J i)).cost := by
  have t : B fun i => (J i).time := a.of_le (fun _ => Machine.time_le_cost _)
  have h (v : ℕ) : (OPRFOneMorePairResult.clean v).cost≤(KM+6*3^42*65*241)*(100*(v+1))^2 := by
    apply (cost_boundedM_le _ (OPRFOneMorePairResult.flags v).1 v).trans
    apply Nat.mul_le_mul_left;apply Nat.pow_le_pow_left
    simp [OPRFOneMorePairResult.body,pcount,EtMM.pcount_pairP,pcount_putW,encodeTuple_cons,encodeTuple_nil];omega
  exact (((MerkleBounds.const 500000).mul a).mul
    (((MerkleBounds.const _).mul (((MerkleBounds.const 100).mul (t.add (MerkleBounds.const 1))).pow 2)).of_le
    (fun i => h (J i).time))).of_le (fun _ => Machine.cost_andThenLin_le_mul ..)
theorem driver {F : X → ROMStatefulDriver.Plan 2 0} {A : X → Machine 2}
    (acost : B fun i => (A i).cost) (piece : ∀ j,B fun i => (ROMStatefulDriver.headM (F i) j).cost+(ROMStatefulDriver.tailM (F i) j).cost) :
    B fun i => (ROMStatefulDriver.machine (F i) (A i) 0 (state empty)).cost := by
  have atime := acost.of_le (f:=fun i => (A i).time) (by intro;unfold Machine.cost;omega)
  let width :=  fun i : X => ROMStatefulDriver.width (F i) (A i).time 0 (state empty)
  have hz : B width := by
    have t := atime;have a := piece 0;have b := piece 1
    simp only [width,ROMStatefulDriver.width,Fin.sum_univ_two];prices
  have hs : B fun i => FSSharedClock.scale (F i) (A i) 0 := by
    have t := atime
    have hb : B fun i => CSM.nn (NonceRouteWorkspace.carrier (width i)) :=
      ((MerkleBounds.const _).add ((MerkleBounds.const 4096).mul hz)).of_le (fun i => (NonceRouteWorkspace.width_eq (width i)).le)
    simp only [FSSharedClock.scale,ROMStatefulDriver.space]
    prices
  apply Poly.of_le _ (fun i => FSSharedClock.bound (F i) (A i) 0)
  have a := acost
  prices

end Foundations.FSUniformPorts
